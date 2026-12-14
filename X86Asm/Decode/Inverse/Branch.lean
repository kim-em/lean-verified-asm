/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Decode.Inverse.Alu

/-!
# The inverse theorem: branches, the stack and the instructions without operands

The `encodeBody` arms of the relative and indirect branches, `ret`, `leave`, `push`/`pop`,
`cbw`/`cwd`, the string instructions, the fixed-opcode instructions, `nop` and `prefetch`.
-/

@[expose] public section

namespace X86Asm.Decode

open X86Asm.Encode

/-- The inverse for an encoding without fields and an instruction without operands: decoding
the concrete bytes. -/
theorem br_inv_closed {n : NormInstr Value} {e : Encoding} (hdisp : e.disp = .none)
    (himm : e.imm = .none) (hargs : n.args = [])
    (hd : decodeCore e.head = .ok (n.fill (fun _ => 0) (fun _ => 0), e.size))
    (hsz : e.size ≤ 15) : Inverse false n e := by
  have hf : ∀ dv iv dv' iv', n.fill dv iv = n.fill dv' iv' := by
    intro dv iv dv' iv'; simp [NormInstr.fill, hargs]
  refine ⟨?_, ⟨?_, ?_⟩, hsz⟩
  · intro dx ix _ _
    simp only [hdisp, himm, Field.size_none, leBytes_zero, List.append_nil]
    rw [hd, hf]
  · intro m hm; simp [hargs] at hm
  · intro v hv; simp [hargs] at hv

/-- The instruction-wide facts for an instruction without operands that doesn't use the address
size, isn't lockable and isn't an indirect branch or a string instruction. -/
theorem br_closed_facts {n : NormInstr Value} (hc : Checked n) (hm : n.hasMem = false)
    (hu : n.mnem.usesAddrSize = false) (hl : n.mnem.lockable = false) (h1 : n.mnem ≠ .jmp)
    (h2 : n.mnem ≠ .call) (h3 : n.mnem ≠ .movs) (h4 : n.mnem ≠ .stos) :
    n.addr = .W64 ∧ n.lock = false ∧ n.notrack = false ∧ n.rep = false := by
  refine ⟨?_, ?_, hc.nt_false h1 h2, hc.rep_false h3 h4⟩
  · rcases hc.addr with h | h
    · exact h
    · have := hc.addr32 h
      simp [hm, hu] at this
  · cases hk : n.lock
    · rfl
    · have := (hc.lock hk).1; rw [hl] at this; cases this

theorem inv_ret {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool} {e : Encoding}
    (hc : Checked ⟨.ret, w, aw, lk, rp, nt, []⟩)
    (h : encodeBody bs ⟨.ret, w, aw, lk, rp, nt, []⟩ mv = .ok e) :
    Inverse false ⟨.ret, w, aw, lk, rp, nt, []⟩ e := by
  obtain ⟨ha, hl, hn, hr⟩ := br_closed_facts hc rfl rfl rfl (by simp) (by simp) (by simp) (by simp)
  have hw := hc.sizeless rfl
  simp only at ha hl hn hr hw
  subst ha hl hn hr hw
  simp only [encodeBody] at h
  obtain rfl : _ = e := Except.ok.inj h
  exact br_inv_closed rfl rfl rfl rfl (by decide)

theorem inv_ud2 {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool} {e : Encoding}
    (hc : Checked ⟨.ud2, w, aw, lk, rp, nt, []⟩)
    (h : encodeBody bs ⟨.ud2, w, aw, lk, rp, nt, []⟩ mv = .ok e) :
    Inverse false ⟨.ud2, w, aw, lk, rp, nt, []⟩ e := by
  obtain ⟨ha, hl, hn, hr⟩ := br_closed_facts hc rfl rfl rfl (by simp) (by simp) (by simp) (by simp)
  have hw := hc.sizeless rfl
  simp only at ha hl hn hr hw
  subst ha hl hn hr hw
  simp only [encodeBody] at h
  obtain rfl : _ = e := Except.ok.inj h
  exact br_inv_closed rfl rfl rfl rfl (by decide)

theorem inv_hlt {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool} {e : Encoding}
    (hc : Checked ⟨.hlt, w, aw, lk, rp, nt, []⟩)
    (h : encodeBody bs ⟨.hlt, w, aw, lk, rp, nt, []⟩ mv = .ok e) :
    Inverse false ⟨.hlt, w, aw, lk, rp, nt, []⟩ e := by
  obtain ⟨ha, hl, hn, hr⟩ := br_closed_facts hc rfl rfl rfl (by simp) (by simp) (by simp) (by simp)
  have hw := hc.sizeless rfl
  simp only at ha hl hn hr hw
  subst ha hl hn hr hw
  simp only [encodeBody] at h
  obtain rfl : _ = e := Except.ok.inj h
  exact br_inv_closed rfl rfl rfl rfl (by decide)

theorem inv_endbr64 {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool} {e : Encoding}
    (hc : Checked ⟨.endbr64, w, aw, lk, rp, nt, []⟩)
    (h : encodeBody bs ⟨.endbr64, w, aw, lk, rp, nt, []⟩ mv = .ok e) :
    Inverse false ⟨.endbr64, w, aw, lk, rp, nt, []⟩ e := by
  obtain ⟨ha, hl, hn, hr⟩ := br_closed_facts hc rfl rfl rfl (by simp) (by simp) (by simp) (by simp)
  have hw := hc.sizeless rfl
  simp only at ha hl hn hr hw
  subst ha hl hn hr hw
  simp only [encodeBody] at h
  obtain rfl : _ = e := Except.ok.inj h
  exact br_inv_closed rfl rfl rfl rfl (by decide)

theorem inv_mfence {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool} {e : Encoding}
    (hc : Checked ⟨.mfence, w, aw, lk, rp, nt, []⟩)
    (h : encodeBody bs ⟨.mfence, w, aw, lk, rp, nt, []⟩ mv = .ok e) :
    Inverse false ⟨.mfence, w, aw, lk, rp, nt, []⟩ e := by
  obtain ⟨ha, hl, hn, hr⟩ := br_closed_facts hc rfl rfl rfl (by simp) (by simp) (by simp) (by simp)
  have hw := hc.sizeless rfl
  simp only at ha hl hn hr hw
  subst ha hl hn hr hw
  simp only [encodeBody] at h
  obtain rfl : _ = e := Except.ok.inj h
  exact br_inv_closed rfl rfl rfl rfl (by decide)

theorem inv_cld {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool} {e : Encoding}
    (hc : Checked ⟨.cld, w, aw, lk, rp, nt, []⟩)
    (h : encodeBody bs ⟨.cld, w, aw, lk, rp, nt, []⟩ mv = .ok e) :
    Inverse false ⟨.cld, w, aw, lk, rp, nt, []⟩ e := by
  obtain ⟨ha, hl, hn, hr⟩ := br_closed_facts hc rfl rfl rfl (by simp) (by simp) (by simp) (by simp)
  have hw := hc.sizeless rfl
  simp only at ha hl hn hr hw
  subst ha hl hn hr hw
  simp only [encodeBody] at h
  obtain rfl : _ = e := Except.ok.inj h
  exact br_inv_closed rfl rfl rfl rfl (by decide)

theorem inv_std {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool} {e : Encoding}
    (hc : Checked ⟨.std, w, aw, lk, rp, nt, []⟩)
    (h : encodeBody bs ⟨.std, w, aw, lk, rp, nt, []⟩ mv = .ok e) :
    Inverse false ⟨.std, w, aw, lk, rp, nt, []⟩ e := by
  obtain ⟨ha, hl, hn, hr⟩ := br_closed_facts hc rfl rfl rfl (by simp) (by simp) (by simp) (by simp)
  have hw := hc.sizeless rfl
  simp only at ha hl hn hr hw
  subst ha hl hn hr hw
  simp only [encodeBody] at h
  obtain rfl : _ = e := Except.ok.inj h
  exact br_inv_closed rfl rfl rfl rfl (by decide)

theorem inv_cbw {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool} {e : Encoding}
    (hc : Checked ⟨.cbw, w, aw, lk, rp, nt, []⟩)
    (h : encodeBody bs ⟨.cbw, w, aw, lk, rp, nt, []⟩ mv = .ok e) :
    Inverse false ⟨.cbw, w, aw, lk, rp, nt, []⟩ e := by
  obtain ⟨ha, hl, hn, hr⟩ := br_closed_facts hc rfl rfl rfl (by simp) (by simp) (by simp) (by simp)
  simp only at ha hl hn hr
  subst ha hl hn hr
  cases w
  · simp only [encodeBody] at h; cases h
  all_goals
    simp only [encodeBody] at h
    obtain rfl : _ = e := Except.ok.inj h
    exact br_inv_closed rfl rfl rfl rfl (by decide)

theorem inv_cwd {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool} {e : Encoding}
    (hc : Checked ⟨.cwd, w, aw, lk, rp, nt, []⟩)
    (h : encodeBody bs ⟨.cwd, w, aw, lk, rp, nt, []⟩ mv = .ok e) :
    Inverse false ⟨.cwd, w, aw, lk, rp, nt, []⟩ e := by
  obtain ⟨ha, hl, hn, hr⟩ := br_closed_facts hc rfl rfl rfl (by simp) (by simp) (by simp) (by simp)
  simp only at ha hl hn hr
  subst ha hl hn hr
  cases w
  · simp only [encodeBody] at h; cases h
  all_goals
    simp only [encodeBody] at h
    obtain rfl : _ = e := Except.ok.inj h
    exact br_inv_closed rfl rfl rfl rfl (by decide)

theorem inv_leave {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool} {e : Encoding}
    (hc : Checked ⟨.leave, w, aw, lk, rp, nt, []⟩)
    (h : encodeBody bs ⟨.leave, w, aw, lk, rp, nt, []⟩ mv = .ok e) :
    Inverse false ⟨.leave, w, aw, lk, rp, nt, []⟩ e := by
  obtain ⟨ha, hl, hn, hr⟩ := br_closed_facts hc rfl rfl rfl (by simp) (by simp) (by simp) (by simp)
  simp only at ha hl hn hr
  subst ha hl hn hr
  cases w
  all_goals first
    | (simp only [encodeBody] at h; cases h; done)
    | (simp only [encodeBody] at h
       obtain rfl : _ = e := Except.ok.inj h
       exact br_inv_closed rfl rfl rfl rfl (by decide))

theorem inv_movs {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool} {e : Encoding}
    (hc : Checked ⟨.movs, w, aw, lk, rp, nt, []⟩)
    (h : encodeBody bs ⟨.movs, w, aw, lk, rp, nt, []⟩ mv = .ok e) :
    Inverse false ⟨.movs, w, aw, lk, rp, nt, []⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hl : lk = false := by
    cases hk : lk
    · rfl
    · have := (hc.lock hk).1; cases this
  simp only at hn
  subst hn hl
  simp only [encodeBody] at h
  obtain rfl : _ = e := Except.ok.inj h
  rcases hc.addr with ha | ha <;> simp only at ha <;> subst ha <;> cases w <;> cases rp <;>
    exact br_inv_closed rfl rfl rfl rfl (by decide)

theorem inv_stos {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool} {e : Encoding}
    (hc : Checked ⟨.stos, w, aw, lk, rp, nt, []⟩)
    (h : encodeBody bs ⟨.stos, w, aw, lk, rp, nt, []⟩ mv = .ok e) :
    Inverse false ⟨.stos, w, aw, lk, rp, nt, []⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hl : lk = false := by
    cases hk : lk
    · rfl
    · have := (hc.lock hk).1; cases this
  simp only at hn
  subst hn hl
  simp only [encodeBody] at h
  obtain rfl : _ = e := Except.ok.inj h
  rcases hc.addr with ha | ha <;> simp only at ha <;> subst ha <;> cases w <;> cases rp <;>
    exact br_inv_closed rfl rfl rfl rfl (by decide)

theorem inv_nop {bs : BranchSize} {mv : Bool} {k : Nat} {w aw : Width} {lk rp nt : Bool}
    {e : Encoding} (hc : Checked ⟨.nop k, w, aw, lk, rp, nt, []⟩)
    (h : encodeBody bs ⟨.nop k, w, aw, lk, rp, nt, []⟩ mv = .ok e) :
    Inverse false ⟨.nop k, w, aw, lk, rp, nt, []⟩ e := by
  obtain ⟨ha, hl, hn, hr⟩ := br_closed_facts hc rfl rfl rfl (by simp) (by simp) (by simp) (by simp)
  have hw := hc.sizeless rfl
  simp only at ha hl hn hr hw
  subst ha hl hn hr hw
  simp only [encodeBody] at h
  match k, h with
  | 0, h => cases h
  | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 8, h | 9, h | 10, h | 11, h =>
    obtain rfl : _ = e := Except.ok.inj h
    exact br_inv_closed rfl rfl rfl rfl (by decide)
  | k + 12, h => cases h

/-- The `done` checks of a `plain` instruction with the `pfx0` prefixes of a 64-bit address
size without `lock`, `notrack` or REX. -/
theorem br_done_plain {n : NormInstr Value} {aw : Width} {o16 : Bool} (hc : Checked n) (c : Ctx)
    (u : Uses)
    (hp : c.pfx = { addr32 := decide (aw = Width.W32), opsize := o16, lock := false, notrack := false })
    (hu : o16 = true → u.opsize = true)
    (hr : c.w = false) (ha : n.addr = aw) (hl : n.lock = false) (hn : n.notrack = false)
    (dv iv : Value → Int) (args : List (Arg Int)) (hargs : args = n.args.map (Arg.fill dv iv))
    (s : List UInt8) :
    (done c u n.mnem n.size args n.rep).run s = .ok (n.fill dv iv, s) := by
  refine done_fill n hc c u dv iv args hargs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ s
  all_goals simp [hp, hr, ha, hl, hn]
  exact hu

/-- An instruction encoded by `plain` with one immediate operand. -/
theorem br_inv_plain1 {n : NormInstr Value} {aw : Width} {o16 : Bool} {u : Uses} {K : ImmKind}
    {rd : D Int} {v : Value} {f : Field} {o : UInt8}
    {ops : List UInt8} (hc : Checked n) (hargs : n.args = [.imm v]) (hk : immKind n.mnem n.size = K)
    (ha : n.addr = aw) (hl : n.lock = false) (hn : n.notrack = false)
    (hu : o16 = true → u.opsize = true) (hf : ImmOK K v f rd)
    (ho : isPfx o.toNat = false) (hrx : ¬(0x40 ≤ o.toNat ∧ o.toNat < 0x50)) (hops : ops.length ≤ 1)
    (hdec : ∀ c N rest,
      c.pfx = { addr32 := decide (aw = Width.W32), opsize := o16, lock := false, notrack := false } →
      (decode1 c N).run (o :: (ops ++ rest)) =
      (do let x ← rd; done c u n.mnem n.size [.imm x] n.rep).run rest) :
    Inverse false n
      (plain { addr32 := decide (aw = Width.W32), opsize := o16, lock := false, notrack := false } false
        (o :: ops) f) := by
  refine inv_plain rfl rfl rfl ho hrx (by simp [hargs]) ?_ ?_ ?_
  · intro v' hv' hs
    simp [hargs] at hv'; subst hv'; rw [hk]; exact hf.sym hs
  · simp only [List.length_cons]
    have : ({ addr32 := decide (aw = Width.W32), opsize := o16, lock := false, notrack := false } :
      Prefixes).bytes.length ≤ 2 := by cases decide (aw = Width.W32) <;> cases o16 <;> decide
    have := hf.size
    omega
  · intro c hp hr dx ix hi N
    rw [hdec c N _ hp, StateT.run_bind, hf.read0 ix hi, except_bind_ok]
    dsimp only
    rw [hk]
    exact br_done_plain hc c u hp hu (by simp [Ctx.w, hr]) ha hl hn _ _ _ (by simp [hargs, Arg.fill]) []

set_option maxRecDepth 8000 in
theorem br_decode1_jcc_short (c : Ctx) (N : Nat) (cc : CondCode) (rest : List UInt8) :
    (decode1 c N).run ((0x70 + UInt8.ofNat cc.num) :: rest) =
      (do let v ← leInt 1; done c {} (.jcc cc) .W64 [.imm v]).run rest := by
  cases cc <;> rfl

set_option maxRecDepth 8000 in
theorem br_decode1_jcc_near (c : Ctx) (N : Nat) (cc : CondCode) (rest : List UInt8) :
    (decode1 c N).run (0x0F :: (0x80 + UInt8.ofNat cc.num) :: rest) =
      (do let v ← leInt 4; done c {} (.jcc cc) .W64 [.imm v]).run rest := by
  cases cc <;> rfl

/-- A relative branch: `plain` with a `relField` immediate. -/
theorem br_inv_rel {n : NormInstr Value} {aw : Width} {v : Value} {f : Field} {b : Nat} {o : UInt8} {g : Bool}
    {ops : List UInt8} (hc : Checked n) (hargs : n.args = [.imm v]) (hk : immKind n.mnem n.size = .rel)
    (ha : n.addr = aw) (hl : n.lock = false) (hn : n.notrack = false)
    (hb : b = 1 ∨ b = 4) (hf : relField b v g = .ok f)
    (ho : isPfx o.toNat = false) (hrx : ¬(0x40 ≤ o.toNat ∧ o.toNat < 0x50)) (hops : ops.length ≤ 1)
    (hdec : ∀ c N rest, (decode1 c N).run (o :: (ops ++ rest)) =
      (do let x ← leInt b; done c {} n.mnem n.size [.imm x] n.rep).run rest) :
    Inverse false n
      (plain { addr32 := decide (aw = Width.W32), lock := false, notrack := false } false
        (o :: ops) f) :=
  br_inv_plain1 (o16 := false) hc hargs hk ha hl hn (by simp) (relField_imm hb hf).1 ho hrx hops
    (fun c N rest _ => hdec c N rest)

theorem inv_jcc {bs : BranchSize} {mv : Bool} {cc : CondCode} {w aw : Width} {lk rp nt : Bool}
    {v : Value} {e : Encoding} (hc : Checked ⟨.jcc cc, w, aw, lk, rp, nt, [.imm v]⟩)
    (h : encodeBody bs ⟨.jcc cc, w, aw, lk, rp, nt, [.imm v]⟩ mv = .ok e) :
    Inverse false ⟨.jcc cc, w, aw, lk, rp, nt, [.imm v]⟩ e := by
  obtain ⟨ha, hl, hn, hr⟩ := br_closed_facts hc rfl rfl rfl (by simp) (by simp) (by simp) (by simp)
  have hw := hc.sizeless rfl
  simp only at ha hl hn hr hw
  subst ha hl hn hr hw
  simp only [encodeBody] at h
  cases bs
  · obtain ⟨f, hf, h⟩ := bind_ok' h
    obtain rfl : _ = e := Except.ok.inj h
    exact br_inv_rel hc rfl rfl rfl rfl rfl (Or.inl rfl) hf (by cases cc <;> decide)
      (by cases cc <;> decide) (by simp) (fun c N rest => br_decode1_jcc_short c N cc rest)
  · obtain ⟨f, hf, h⟩ := bind_ok' h
    obtain rfl : _ = e := Except.ok.inj h
    exact br_inv_rel hc rfl rfl rfl rfl rfl (Or.inr rfl) hf (by decide)
      (by decide) (by simp) (fun c N rest => br_decode1_jcc_near c N cc rest)

theorem br_nt_imm {n : NormInstr Value} {v : Value} (hc : Checked n) (hargs : n.args = [.imm v]) :
    n.notrack = false := by
  have := hc.notrack
  simp only [NormInstr.notrackOk, hargs] at this
  cases hn : n.notrack
  · rfl
  · simp [hn, Arg.isImm] at this

theorem br_lock_false {n : NormInstr Value} (hc : Checked n) (hl : n.mnem.lockable = false) :
    n.lock = false := by
  cases hk : n.lock
  · rfl
  · have := (hc.lock hk).1; rw [hl] at this; cases this

theorem inv_jmp_rel {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {v : Value} {e : Encoding} (hc : Checked ⟨.jmp, w, aw, lk, rp, nt, [.imm v]⟩)
    (h : encodeBody bs ⟨.jmp, w, aw, lk, rp, nt, [.imm v]⟩ mv = .ok e) :
    Inverse false ⟨.jmp, w, aw, lk, rp, nt, [.imm v]⟩ e := by
  have hn := br_nt_imm hc rfl
  have hl := br_lock_false hc rfl
  have hr := hc.rep_false (by simp) (by simp)
  have hw := hc.sizeless rfl
  have ha : aw = .W64 := by
    rcases hc.addr with h | h
    · exact h
    · have := hc.addr32 h; simp [NormInstr.hasMem, Mnem.usesAddrSize] at this
  simp only at hn hl hr hw
  subst hn hl hr hw ha
  simp only [encodeBody] at h
  cases bs
  · obtain ⟨f, hf, h⟩ := bind_ok' h
    obtain rfl : _ = e := Except.ok.inj h
    exact br_inv_rel hc rfl rfl rfl rfl rfl (Or.inl rfl) hf (by decide) (by decide) (by simp)
      (fun c N rest => rfl)
  · obtain ⟨f, hf, h⟩ := bind_ok' h
    obtain rfl : _ = e := Except.ok.inj h
    exact br_inv_rel hc rfl rfl rfl rfl rfl (Or.inr rfl) hf (by decide) (by decide) (by simp)
      (fun c N rest => rfl)

theorem inv_call_rel {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {v : Value} {e : Encoding} (hc : Checked ⟨.call, w, aw, lk, rp, nt, [.imm v]⟩)
    (h : encodeBody bs ⟨.call, w, aw, lk, rp, nt, [.imm v]⟩ mv = .ok e) :
    Inverse false ⟨.call, w, aw, lk, rp, nt, [.imm v]⟩ e := by
  have hn := br_nt_imm hc rfl
  have hl := br_lock_false hc rfl
  have hr := hc.rep_false (by simp) (by simp)
  have hw := hc.sizeless rfl
  have ha : aw = .W64 := by
    rcases hc.addr with h | h
    · exact h
    · have := hc.addr32 h; simp [NormInstr.hasMem, Mnem.usesAddrSize] at this
  simp only at hn hl hr hw
  subst hn hl hr hw ha
  simp only [encodeBody] at h
  obtain ⟨f, hf, h⟩ := bind_ok' h
  obtain rfl : _ = e := Except.ok.inj h
  exact br_inv_rel hc rfl rfl rfl rfl rfl (Or.inr rfl) hf (by decide) (by decide) (by simp)
    (fun c N rest => rfl)

theorem inv_jrcxz {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {v : Value} {e : Encoding} (hc : Checked ⟨.jrcxz, w, aw, lk, rp, nt, [.imm v]⟩)
    (h : encodeBody bs ⟨.jrcxz, w, aw, lk, rp, nt, [.imm v]⟩ mv = .ok e) :
    Inverse false ⟨.jrcxz, w, aw, lk, rp, nt, [.imm v]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hl := br_lock_false hc rfl
  have hr := hc.rep_false (by simp) (by simp)
  have hw := hc.sizeless rfl
  simp only at hn hl hr hw
  subst hn hl hr hw
  simp only [encodeBody] at h
  obtain ⟨f, hf, h⟩ := bind_ok' h
  obtain rfl : _ = e := Except.ok.inj h
  exact br_inv_rel hc rfl rfl rfl rfl rfl (Or.inl rfl) hf (by decide) (by decide) (by simp)
    (fun c N rest => rfl)

/-! ## Instructions with a ModRM byte -/

/-- `decode1` at `FF`, up to the ModRM byte. -/
theorem br_decode1_ff (c : Ctx) (N : Nat) (rest : List UInt8) :
    (decode1 c N).run (0xFF :: rest) = (do
      let m ← ModRM.read
      match (0xFF : Nat), m.reg with
      | _, 0 | _, 1 =>
        let w := c.size ((0xFF : Nat) = 0xFE)
        done c sized (if m.reg = 0 then .inc else .dec) w [← rmGpr c w m]
      | 0xFF, 2 => done c {} .call .W64 [← rmGpr c .W64 m]
      | 0xFF, 4 => done c {} .jmp .W64 [← rmGpr c .W64 m]
      | 0xFF, 6 => done c { opsize := true } .push c.size64 [← rmGpr c c.size64 m]
      | _, _ => fail "an unsupported FE/FF form" : D (NormInstr Int)).run rest := rfl

theorem br_pfx0_len (a l nt : Bool) :
    ({ addr32 := a, lock := l, notrack := nt } : Prefixes).bytes.length ≤ 3 := by
  cases a <;> cases l <;> cases nt <;> decide

/-- An indirect `jmp` or `call` (`FF /4`, `FF /2`). -/
theorem br_inv_ind {mn : Mnem} {k : Nat} {w aw : Width} {lk nt : Bool} {t : Arg Value}
    {e : Encoding} (hc : Checked ⟨mn, w, aw, lk, false, nt, [t]⟩)
    (hk : k < 8)
    (hdec : ∀ c N md rm tail, md < 4 → rm < 8 →
      (decode1 c N).run (0xFF :: ModRM.byte ⟨md, k, rm⟩ :: tail) =
      (do let x ← rmGpr c .W64 ⟨md, k, rm⟩; done c {} mn w [x]).run tail)
    (h : (do
      let t ← rmOf .W64 t
      withModRM { addr32 := decide (aw = Width.W32), lock := lk, notrack := nt } false [0xFF]
        (.digit k) (← encodeRm aw t)) = .ok e) :
    Inverse false ⟨mn, w, aw, lk, false, nt, [t]⟩ e := by
  obtain ⟨t', ht, h⟩ := bind_ok' h
  obtain ⟨r, hr, he⟩ := bind_ok' h
  obtain ⟨rfl, hshape⟩ := rmOf_ok ht
  have hrm := encodeRm_ok hr
  refine inv_modrm he hrm rfl rfl rfl (by decide) (by decide) ?_ rfl ?_ rfl ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · intro v hv; simp at hv; subst hv
    rcases hshape with ⟨x, h', -⟩ | ⟨m, h'⟩ <;> cases h'
  · have := br_pfx0_len (decide (aw = Width.W32)) lk nt
    have := seg_len_le r.seg
    simp only [Field.size_none, List.length_cons, List.length_nil] at *
    omega
  · intro c hctx dx ix hd hi N
    simp only [List.nil_append, RegField.digit, Nat.mod_eq_of_lt hk]
    rw [hdec c N _ _ _ hrm.md hrm.rm, StateT.run_bind, rmGpr_read hrm hshape hctx.rmc _ dx hd _ _ rfl,
      except_bind_ok]
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp) (by simp) (by simp)
      _ _ _ rfl _

theorem inv_jmp_ind {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {t : Arg Value} {e : Encoding} (hc : Checked ⟨.jmp, w, aw, lk, rp, nt, [t]⟩)
    (ht : ∀ v, t = Arg.imm v → False)
    (h : encodeBody bs ⟨.jmp, w, aw, lk, rp, nt, [t]⟩ mv = .ok e) :
    Inverse false ⟨.jmp, w, aw, lk, rp, nt, [t]⟩ e := by
  have hr := hc.rep_false (by simp) (by simp)
  have hw := hc.sizeless rfl
  simp only at hr hw
  subst hr hw
  have hd : ∀ c N md rm tail, md < 4 → rm < 8 →
      (decode1 c N).run (0xFF :: ModRM.byte ⟨md, 4, rm⟩ :: tail) =
      (do let x ← rmGpr c .W64 ⟨md, 4, rm⟩; done c {} .jmp .W64 [x]).run tail := by
    intro c N md rm tail h1 h3
    rw [br_decode1_ff, StateT.run_bind, ModRM.read_byte _ _ _ h1 (by decide) h3, except_bind_ok]
    rfl
  cases t with
  | imm v => exact (ht v rfl).elim
  | _ => simp only [encodeBody] at h; exact br_inv_ind hc (by decide) hd h

theorem inv_call_ind {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {t : Arg Value} {e : Encoding} (hc : Checked ⟨.call, w, aw, lk, rp, nt, [t]⟩)
    (ht : ∀ v, t = Arg.imm v → False)
    (h : encodeBody bs ⟨.call, w, aw, lk, rp, nt, [t]⟩ mv = .ok e) :
    Inverse false ⟨.call, w, aw, lk, rp, nt, [t]⟩ e := by
  have hr := hc.rep_false (by simp) (by simp)
  have hw := hc.sizeless rfl
  simp only at hr hw
  subst hr hw
  have hd : ∀ c N md rm tail, md < 4 → rm < 8 →
      (decode1 c N).run (0xFF :: ModRM.byte ⟨md, 2, rm⟩ :: tail) =
      (do let x ← rmGpr c .W64 ⟨md, 2, rm⟩; done c {} .call .W64 [x]).run tail := by
    intro c N md rm tail h1 h3
    rw [br_decode1_ff, StateT.run_bind, ModRM.read_byte _ _ _ h1 (by decide) h3, except_bind_ok]
    rfl
  cases t with
  | imm v => exact (ht v rfl).elim
  | _ => simp only [encodeBody] at h; exact br_inv_ind hc (by decide) hd h

/-! ## The stack -/

theorem br_size64 {c : Ctx} {w : Width} (h : c.pfx.opsize = decide (w = Width.W16))
    (hw : w = .W64 ∨ w = .W16) : c.size64 = w := by
  simp only [Ctx.size64, h]
  rcases hw with rfl | rfl <;> rfl

set_option maxRecDepth 8000 in
theorem br_decode1_50 (c : Ctx) (N k : Nat) (hk : k < 8) (rest : List UInt8) :
    (decode1 c N).run ((0x50 + UInt8.ofNat k) :: rest) =
      (done c { opsize := true } .push c.size64
        [.reg (regOfNum c.size64 (k + c.b) c.hasRex)]).run rest := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

set_option maxRecDepth 8000 in
theorem br_decode1_58 (c : Ctx) (N k : Nat) (hk : k < 8) (rest : List UInt8) :
    (decode1 c N).run ((0x58 + UInt8.ofNat k) :: rest) =
      (done c { opsize := true } .pop c.size64
        [.reg (regOfNum c.size64 (k + c.b) c.hasRex)]).run rest := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-- `push`/`pop` of a register (`50`+r, `58`+r). -/
theorem br_inv_stack_reg {mn : Mnem} {w : Width} {x : RegW} {last : UInt8} {e : Encoding}
    (hc : Checked ⟨mn, w, .W64, false, false, false, [.reg x]⟩) (hw : w = .W64 ∨ w = .W16)
    (hlast : ∀ k, k < 8 → isPfx (last + UInt8.ofNat k).toNat = false ∧
      ¬(0x40 ≤ (last + UInt8.ofNat k).toNat ∧ (last + UInt8.ofNat k).toNat < 0x50))
    (hdec : ∀ c N k, k < 8 → ∀ rest, (decode1 c N).run ((last + UInt8.ofNat k) :: rest) =
      (done c { opsize := true } mn c.size64
        [.reg (regOfNum c.size64 (k + c.b) c.hasRex)]).run rest)
    (h : (do
      let r ← gprOf w (.reg x)
      withOpReg { addr32 := decide (Width.W64 = Width.W32), opsize := decide (w = Width.W16) } false []
        last (.ofReg r)) = .ok e) :
    Inverse false ⟨mn, w, .W64, false, false, false, [.reg x]⟩ e := by
  obtain ⟨r, hr, he⟩ := bind_ok' h
  obtain ⟨hr, hsw⟩ := gprOf_ok hr
  simp only [Arg.reg.injEq] at hr
  subst hr
  have hk : (RegField.ofReg x).num % 8 < 8 := Nat.mod_lt _ (by decide)
  refine inv_opreg he _ [] rfl rfl rfl (hlast _ hk).1 (hlast _ hk).2 (by simp) (by simp) ?_ ?_
  · have : ({ addr32 := decide (Width.W64 = Width.W32), opsize := decide (w = Width.W16) } :
      Prefixes).bytes.length ≤ 2 := by cases decide (w = Width.W16) <;> decide
    simp only [List.length_nil, Field.size_none]
    omega
  · intro c hctx dx ix _ N
    simp only [List.nil_append, Field.size_none, leBytes_zero]
    have hp := hctx.pfx
    rw [hdec c N _ hk, br_size64 (by rw [hp]) hw]
    have hreg : regOfNum w ((RegField.ofReg x).num % 8 + c.b) c.hasRex = x := by
      rw [hctx.b]
      show regOfNum w ((regInfo x.reg).num % 8 + if 8 ≤ (regInfo x.reg).num then 8 else 0) _ = _
      rw [num_split _ (regInfo_num_lt _), ← hsw]
      exact regOfNum_info x _ hctx.needs hctx.high
    rw [hreg]
    exact br_done_plain (aw := .W64) hc c _ hp (by simp) hctx.w rfl rfl rfl _ _ _ rfl []

theorem br_decode1_8f (c : Ctx) (N : Nat) (rest : List UInt8) :
    (decode1 c N).run (0x8F :: rest) = (do
      let m ← ModRM.read
      unless m.reg = 0 do fail "8F /1-/7"
      done c { opsize := true } .pop c.size64 [← rmGpr c c.size64 m] : D (NormInstr Int)).run rest :=
  rfl

/-- `push`/`pop` of memory (`FF /6`, `8F /0`). -/
theorem br_inv_stack_mem {mn : Mnem} {w aw : Width} {m : Encode.Mem Value} {o : UInt8} {k : Nat}
    {e : Encoding} (hc : Checked ⟨mn, w, aw, false, false, false, [.mem m]⟩)
    (hw : w = .W64 ∨ w = .W16) (hk : k < 8) (ho : isPfx o.toNat = false)
    (hrx : ¬(0x40 ≤ o.toNat ∧ o.toNat < 0x50))
    (hdec : ∀ c N md rm tail, md < 4 → rm < 8 →
      (decode1 c N).run (o :: ModRM.byte ⟨md, k, rm⟩ :: tail) =
      (do let x ← rmGpr c c.size64 ⟨md, k, rm⟩; done c { opsize := true } mn c.size64 [x]).run tail)
    (h : (do
      let r ← encodeRm aw (.mem m)
      withModRM { addr32 := decide (aw = Width.W32), opsize := decide (w = Width.W16) } false [o]
        (.digit k) r) = .ok e) :
    Inverse false ⟨mn, w, aw, false, false, false, [.mem m]⟩ e := by
  obtain ⟨r, hr, he⟩ := bind_ok' h
  have hrm := encodeRm_ok hr
  have hshape : (∃ x, Arg.mem m = .reg x ∧ x.w = w) ∨ ∃ m', Arg.mem m = .mem m' := Or.inr ⟨m, rfl⟩
  refine inv_modrm he hrm rfl rfl rfl ho hrx ?_ rfl ?_ rfl ?_ ?_
  · intro m' hm; simp at hm; rw [hm]
  · intro v hv; simp at hv
  · have : ({ addr32 := decide (aw = Width.W32), opsize := decide (w = Width.W16) } :
      Prefixes).bytes.length ≤ 2 := by
      cases decide (aw = Width.W32) <;> cases decide (w = Width.W16) <;> decide
    have := seg_len_le r.seg
    simp only [Field.size_none, List.length_cons, List.length_nil] at *
    omega
  · intro c hctx dx ix hd hi N
    simp only [List.nil_append, RegField.digit, Nat.mod_eq_of_lt hk]
    rw [hdec c N _ _ _ hrm.md hrm.rm, br_size64 (by rw [hctx.pfx]) hw, StateT.run_bind,
      rmGpr_read hrm hshape hctx.rmc _ dx hd (dispVal r.disp dx) (immVal (immKind mn w) .none ix)
        rfl, except_bind_ok]
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp) (by simp) (by simp)
      (dispVal r.disp dx) (immVal (immKind mn w) .none ix) _ rfl _

theorem br_stack_facts {mn : Mnem} {w aw : Width} {lk rp nt : Bool} {src : Arg Value}
    (hc : Checked ⟨mn, w, aw, lk, rp, nt, [src]⟩) (hl : mn.lockable = false) (h1 : mn ≠ .jmp)
    (h2 : mn ≠ .call) (h3 : mn ≠ .movs) (h4 : mn ≠ .stos) (hu : mn.usesAddrSize = false) :
    lk = false ∧ rp = false ∧ nt = false ∧ (src.isMem = false → aw = .W64) := by
  refine ⟨br_lock_false hc hl, hc.rep_false h3 h4, hc.nt_false h1 h2, ?_⟩
  intro hm
  rcases hc.addr with h | h
  · exact h
  · have := hc.addr32 h
    simp only [NormInstr.hasMem, List.any_cons, List.any_nil, Bool.or_false, hu] at this
    cases src <;> simp_all [Arg.isMem]

theorem inv_push {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {src : Arg Value} {e : Encoding} (hc : Checked ⟨.push, w, aw, lk, rp, nt, [src]⟩)
    (h : encodeBody bs ⟨.push, w, aw, lk, rp, nt, [src]⟩ mv = .ok e) :
    Inverse false ⟨.push, w, aw, lk, rp, nt, [src]⟩ e := by
  obtain ⟨hl, hr, hn, ha⟩ := br_stack_facts hc rfl (by simp) (by simp) (by simp) (by simp) rfl
  subst hl hr hn
  simp only [encodeBody] at h
  split at h
  · rename_i hw
    cases src with
    | reg x =>
      have ha := ha rfl; subst ha
      simp only [ite_true] at h
      exact br_inv_stack_reg hc hw (by decide) (br_decode1_50) h
    | mem m =>
      simp only [ite_true] at h
      refine br_inv_stack_mem hc hw (by decide) (by decide) (by decide) ?_ h
      intro c N md rm tail h1 h3
      rw [br_decode1_ff, StateT.run_bind, ModRM.read_byte _ _ _ h1 (by decide) h3, except_bind_ok]
      rfl
    | imm v =>
      have ha := ha rfl; subst ha
      simp only [decide_true, Bool.not_true, Bool.false_eq_true, ite_false] at h
      have hw8 : w ≠ .W8 := by rcases hw with rfl | rfl <;> decide
      split at h
      · rename_i hv
        obtain ⟨f, hf, h⟩ := bind_ok' h
        obtain rfl : _ = e := Except.ok.inj h
        refine br_inv_plain1 (u := { opsize := true }) hc rfl rfl rfl rfl rfl (by simp)
          (imm8s_ok hv hw8 hf).1 (by decide) (by decide) (by simp) ?_
        intro c N rest hp
        rw [show (decode1 c N).run (0x6A :: ([] ++ rest)) = (leInt 1 >>= fun x =>
          done c { opsize := true } .push c.size64 [.imm x]).run rest from rfl,
          br_size64 (by rw [hp]) hw]
      · obtain ⟨f, hf, h⟩ := bind_ok' h
        obtain rfl : _ = e := Except.ok.inj h
        refine br_inv_plain1 (u := { opsize := true }) hc rfl rfl rfl rfl rfl (by simp)
          (immZ_ok hf).1 (by decide) (by decide) (by simp) ?_
        intro c N rest hp
        rw [show (decode1 c N).run (0x68 :: ([] ++ rest)) = (Decode.immZ c.size64 >>= fun x =>
          done c { opsize := true } .push c.size64 [.imm x]).run rest from rfl,
          br_size64 (by rw [hp]) hw]
    | xmm _ => cases h
  · cases h

theorem inv_pop {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {src : Arg Value} {e : Encoding} (hc : Checked ⟨.pop, w, aw, lk, rp, nt, [src]⟩)
    (h : encodeBody bs ⟨.pop, w, aw, lk, rp, nt, [src]⟩ mv = .ok e) :
    Inverse false ⟨.pop, w, aw, lk, rp, nt, [src]⟩ e := by
  obtain ⟨hl, hr, hn, ha⟩ := br_stack_facts hc rfl (by simp) (by simp) (by simp) (by simp) rfl
  subst hl hr hn
  simp only [encodeBody] at h
  split at h
  · rename_i hw
    cases src with
    | reg x =>
      have ha := ha rfl; subst ha
      simp only at h
      exact br_inv_stack_reg hc hw (by decide) (br_decode1_58) h
    | mem m =>
      simp only at h
      refine br_inv_stack_mem hc hw (by decide) (by decide) (by decide) ?_ h
      intro c N md rm tail h1 h3
      rw [br_decode1_8f, StateT.run_bind, ModRM.read_byte _ _ _ h1 (by decide) h3, except_bind_ok]
      rfl
    | imm v => simp at h
    | xmm _ => cases h
  · cases h

/-! ## `prefetch` -/

theorem br_decode1_prefetch (c : Ctx) (N : Nat) (rest : List UInt8) :
    (decode1 c N).run (0x0F :: 0x18 :: rest) = (do
      let m ← ModRM.read
      let h ← prefetchOf m.reg
      done c {} (.prefetch h) .W64 [← rmMem c m] : D (NormInstr Int)).run rest := rfl

theorem br_prefetchOf (h : PrefetchLevel) (s : List UInt8) :
    (prefetchOf (h.digit % 8)).run s = .ok (h, s) := by
  cases h <;> rfl

theorem inv_prefetch {bs : BranchSize} {mv : Bool} {pl : PrefetchLevel} {w aw : Width}
    {lk rp nt : Bool} {m : Encode.Mem Value} {e : Encoding}
    (hc : Checked ⟨.prefetch pl, w, aw, lk, rp, nt, [.mem m]⟩)
    (h : encodeBody bs ⟨.prefetch pl, w, aw, lk, rp, nt, [.mem m]⟩ mv = .ok e) :
    Inverse false ⟨.prefetch pl, w, aw, lk, rp, nt, [.mem m]⟩ e := by
  have hn := hc.nt_false (by simp) (by simp)
  have hr := hc.rep_false (by simp) (by simp)
  have hl := br_lock_false hc rfl
  have hw := hc.sizeless rfl
  simp only at hn hr hl hw
  subst hn hr hl hw
  simp only [encodeBody] at h
  obtain ⟨r, hr, he⟩ := bind_ok' h
  have hrm := encodeRm_ok hr
  refine inv_modrm he hrm rfl rfl rfl (by decide) (by decide) ?_ rfl ?_ rfl ?_ ?_
  · intro m' hm; simp at hm; rw [hm]
  · intro v hv; simp at hv
  · have := br_pfx0_len (decide (aw = Width.W32)) false false
    have := seg_len_le r.seg
    simp only [Field.size_none, List.length_cons, List.length_nil] at *
    omega
  · intro c hctx dx ix hd hi N
    simp only [List.cons_append, List.nil_append, RegField.digit]
    rw [br_decode1_prefetch, StateT.run_bind,
      ModRM.read_byte _ _ _ hrm.md (Nat.mod_lt _ (by decide)) hrm.rm, except_bind_ok]
    dsimp only
    rw [StateT.run_bind, br_prefetchOf, except_bind_ok]
    dsimp only
    rw [StateT.run_bind, rmMem_read hrm hctx.rmc _ dx hd (dispVal r.disp dx)
      (immVal (immKind (.prefetch pl) .W64) .none ix) rfl, except_bind_ok]
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp) (by simp) (by simp)
      _ _ _ rfl _

end X86Asm.Decode
