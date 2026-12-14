/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Decode.Inverse.Alu

/-!
# The inverse theorem: SSE forms

The legacy SSE moves, the packed and scalar operations (`SseOp`, with their `66`, `F3` or
`F2` prefix), `pshufd`, the `movd`/`movq` forms, and the conversions between integers and
scalars (`cvtsi2ss`/`cvtsi2sd`, `cvttss2si`/`cvttsd2si`, `REX.W` for 64 bits). Their decoding
goes through `decode0F` and the mandatory prefix (`Ctx.mand`).
-/

@[expose] public section

namespace X86Asm.Decode

open X86Asm.Encode

/-- The mandatory-prefix uses of the SSE forms. -/
def sse_mand : Uses := { opsize := true, rep := true }

/-- The prefix and opcodes of a legacy SSE move, as `encodeBody` chooses them. -/
def sse_movP : SseMov → Bool × Option RepPfx × UInt8 × UInt8
  | .movups => (false, none, 0x10, 0x11) | .movaps => (false, none, 0x28, 0x29)
  | .movapd => (true, none, 0x28, 0x29) | .movdqa => (true, none, 0x6F, 0x7F)
  | .movdqu => (false, some .f3, 0x6F, 0x7F) | .movss => (false, some .f3, 0x10, 0x11)
  | .movsd => (false, some .f2, 0x10, 0x11)

/-- The mandatory prefix (`66`, `F3`/`F2`) and the opcode of an `SseOp` (packed or scalar), as
`encodeBody` chooses them. -/
def sse_opP : SseOp → Bool × Option RepPfx × UInt8
  | .addps => (false, none, 0x58) | .subps => (false, none, 0x5C)
  | .paddd => (true, none, 0xFE) | .andps => (false, none, 0x54)
  | .andpd => (true, none, 0x54) | .andnps => (false, none, 0x55)
  | .andnpd => (true, none, 0x55) | .orps => (false, none, 0x56)
  | .orpd => (true, none, 0x56) | .xorps => (false, none, 0x57)
  | .xorpd => (true, none, 0x57) | .pand => (true, none, 0xDB)
  | .pandn => (true, none, 0xDF) | .por => (true, none, 0xEB) | .pxor => (true, none, 0xEF)
  | .addss => (false, some .f3, 0x58) | .addsd => (false, some .f2, 0x58)
  | .subss => (false, some .f3, 0x5C) | .subsd => (false, some .f2, 0x5C)
  | .mulss => (false, some .f3, 0x59) | .mulsd => (false, some .f2, 0x59)
  | .divss => (false, some .f3, 0x5E) | .divsd => (false, some .f2, 0x5E)
  | .sqrtss => (false, some .f3, 0x51) | .sqrtsd => (false, some .f2, 0x51)
  | .minss => (false, some .f3, 0x5D) | .minsd => (false, some .f2, 0x5D)
  | .maxss => (false, some .f3, 0x5F) | .maxsd => (false, some .f2, 0x5F)
  | .cvtss2sd => (false, some .f3, 0x5A) | .cvtsd2ss => (false, some .f2, 0x5A)
  | .ucomiss => (false, none, 0x2E) | .ucomisd => (true, none, 0x2E)
  | .comiss => (false, none, 0x2F) | .comisd => (true, none, 0x2F)

theorem sse_dec_ld (c : Ctx) (N : Nat) (op : SseMov) (rest : List UInt8)
    (hp : c.pfx.opsize = (sse_movP op).1) (hr : c.pfx.rep = (sse_movP op).2.1) :
    (decode1 c N).run (0x0F :: (sse_movP op).2.2.1 :: rest) =
      (do
        let m ← ModRM.read
        let s ← rmXmm c m
        done c sse_mand (.sseMov op) .W64 [regXmm c m, s]).run rest := by
  obtain ⟨⟨seg, a, os, l, rp, cs, e66, nt⟩, rex⟩ := c
  simp only at hp hr; subst hp hr
  cases op <;> rfl

theorem sse_dec_st (c : Ctx) (N : Nat) (op : SseMov) (rest : List UInt8)
    (hp : c.pfx.opsize = (sse_movP op).1) (hr : c.pfx.rep = (sse_movP op).2.1) :
    (decode1 c N).run (0x0F :: (sse_movP op).2.2.2 :: rest) =
      (do
        let m ← ModRM.read
        let s ← rmXmm c m
        done c sse_mand (.sseMov op) .W64 [s, regXmm c m]).run rest := by
  obtain ⟨⟨seg, a, os, l, rp, cs, e66, nt⟩, rex⟩ := c
  simp only at hp hr; subst hp hr
  cases op <;> rfl

theorem sse_dec_op (c : Ctx) (N : Nat) (op : SseOp) (rest : List UInt8)
    (hp : c.pfx.opsize = (sse_opP op).1) (hr : c.pfx.rep = (sse_opP op).2.1) :
    (decode1 c N).run (0x0F :: (sse_opP op).2.2 :: rest) =
      (do
        let m ← ModRM.read
        let s ← rmXmm c m
        done c sse_mand (.sseOp op) .W64 [regXmm c m, s]).run rest := by
  obtain ⟨⟨seg, a, os, l, rp, cs, e66, nt⟩, rex⟩ := c
  simp only at hp hr; subst hp hr
  cases op <;> rfl

theorem sse_dec_pshufd (c : Ctx) (N : Nat) (rest : List UInt8)
    (hp : c.pfx.opsize = true) (hr : c.pfx.rep = none) :
    (decode1 c N).run (0x0F :: 0x70 :: rest) =
      (do
        let m ← ModRM.read
        let s ← rmXmm c m
        let v ← leU 1
        done c sse_mand .pshufd .W64 [regXmm c m, s, .imm v]).run rest := by
  obtain ⟨⟨seg, a, os, l, rp, cs, e66, nt⟩, rex⟩ := c
  simp only at hp hr; subst hp hr
  rfl

theorem sse_dec_6E (c : Ctx) (N : Nat) (rest : List UInt8)
    (hp : c.pfx.opsize = true) (hr : c.pfx.rep = none) :
    (decode1 c N).run (0x0F :: 0x6E :: rest) =
      (do
        let m ← ModRM.read
        let s ← rmGpr c (if c.w then Width.W64 else .W32) m
        done c { sse_mand with w := true } .movdIn (if c.w then Width.W64 else .W32)
          [regXmm c m, s]).run rest := by
  obtain ⟨⟨seg, a, os, l, rp, cs, e66, nt⟩, rex⟩ := c
  simp only at hp hr; subst hp hr
  rfl

theorem sse_dec_7E66 (c : Ctx) (N : Nat) (rest : List UInt8)
    (hp : c.pfx.opsize = true) (hr : c.pfx.rep = none) :
    (decode1 c N).run (0x0F :: 0x7E :: rest) =
      (do
        let m ← ModRM.read
        let s ← rmGpr c (if c.w then Width.W64 else .W32) m
        done c { sse_mand with w := true } .movdOut (if c.w then Width.W64 else .W32)
          [s, regXmm c m]).run rest := by
  obtain ⟨⟨seg, a, os, l, rp, cs, e66, nt⟩, rex⟩ := c
  simp only at hp hr; subst hp hr
  rfl

theorem sse_dec_7EF3 (c : Ctx) (N : Nat) (rest : List UInt8)
    (hp : c.pfx.opsize = false) (hr : c.pfx.rep = some .f3) :
    (decode1 c N).run (0x0F :: 0x7E :: rest) =
      (do
        let m ← ModRM.read
        if m.md = 3 then
          let s ← rmXmm c m
          done c sse_mand .movqXX .W64 [regXmm c m, s]
        else
          let s ← rmMem c m
          done c sse_mand .movdIn .W64 [regXmm c m, s]).run rest := by
  obtain ⟨⟨seg, a, os, l, rp, cs, e66, nt⟩, rex⟩ := c
  simp only at hp hr; subst hp hr
  rfl

theorem sse_dec_D6 (c : Ctx) (N : Nat) (rest : List UInt8)
    (hp : c.pfx.opsize = true) (hr : c.pfx.rep = none) :
    (decode1 c N).run (0x0F :: 0xD6 :: rest) =
      (do
        let m ← ModRM.read
        if m.md = 3 then
          let s ← rmXmm c m
          done c sse_mand .movqXX .W64 [s, regXmm c m]
        else
          let s ← rmMem c m
          done c sse_mand .movdOut .W64 [s, regXmm c m]).run rest := by
  obtain ⟨⟨seg, a, os, l, rp, cs, e66, nt⟩, rex⟩ := c
  simp only at hp hr; subst hp hr
  rfl

theorem sse_lock_false {n : NormInstr Value} (hc : Checked n) (h : n.mnem.lockable = false) :
    n.lock = false := by
  cases hl : n.lock
  · rfl
  · have := (hc.lock hl).1; rw [h] at this; cases this

/-- The prefixes of an SSE form (no `lock`, no `notrack`). -/
def sse_pfx (a o : Bool) (r : Option RepPfx) : Prefixes := { addr32 := a, opsize := o, rep := r }

theorem sse_pfx_len (a o : Bool) (r : Option RepPfx) :
    (sse_pfx a o r).bytes.length =
      (if a then 1 else 0) + (if o then 1 else 0) + (if r.isSome then 1 else 0) := by
  cases a <;> cases o <;> rcases r with _ | x <;> (try cases x) <;> rfl

theorem sse_size (seg : Option Segment) (a o : Bool) (r : Option RepPfx) (k : Nat) (hk : k ≤ 1)
    (h : ¬(o = true ∧ r.isSome = true)) :
    (if seg.isSome = true then 1 else 0) + (sse_pfx a o r).bytes.length + 2 + k ≤ 8 := by
  rw [sse_pfx_len]
  cases seg.isSome <;> cases a <;> cases o <;> cases r.isSome <;> simp_all <;> omega

theorem sse_xmmShape {s s' : Arg Value} (h : xmmRmOf s = .ok s') :
    s' = s ∧ ((∃ n, s = .xmm n ∧ n < 16) ∨ ∃ m, s = .mem m) := xmmRmOf_ok h

/-- The legacy SSE moves. -/
theorem inv_sseMov {bs : BranchSize} {mv : Bool} {op : SseMov} {w aw : Width} {lk rp nt : Bool}
    {d s : Arg Value} {e : Encoding}
    (hc : Checked ⟨.sseMov op, w, aw, lk, rp, nt, [d, s]⟩)
    (h : encodeBody bs ⟨.sseMov op, w, aw, lk, rp, nt, [d, s]⟩ mv = .ok e) :
    Inverse false ⟨.sseMov op, w, aw, lk, rp, nt, [d, s]⟩ e := by
  have hw := hc.sizeless rfl
  have hrp := hc.rep_false (by simp) (by simp)
  have hlk := sse_lock_false hc rfl
  have hnt := hc.nt_false (by simp) (by simp)
  simp only at hw hrp hlk hnt
  subst hw hrp hlk hnt
  simp only [encodeBody] at h
  cases d with
  | xmm dn =>
    obtain ⟨x, hx, h⟩ := bind_ok' h
    obtain ⟨hxe, hxn⟩ := xmmOf_ok hx
    cases hxe
    obtain ⟨s', hs', h⟩ := bind_ok' h
    obtain ⟨rfl, hshape⟩ := xmmRmOf_ok hs'
    obtain ⟨r, hr, he⟩ := bind_ok' h
    have hrm := encodeRm_ok hr
    have he' : withModRM (sse_pfx (decide (aw = .W32)) (sse_movP op).1 (sse_movP op).2.1) false [0x0F, (sse_movP op).2.2.1] { num := dn } r = .ok e := by
      cases op <;> exact he
    refine inv_modrm he' hrm rfl rfl rfl (by decide) (by decide) ?_ rfl ?_ rfl ?_ ?_
    · intro m hm; simp at hm; exact hm.symm
    · rcases hshape with ⟨_, rfl, _⟩ | ⟨_, rfl⟩ <;> simp
    · exact sse_size _ _ _ _ 0 (by omega) (by cases op <;> decide)
    · intro c hctx dx ix hd hi N
      have h1 : c.pfx.opsize = (sse_movP op).1 := by rw [hctx.pfx]; rfl
      have h2 : c.pfx.rep = (sse_movP op).2.1 := by rw [hctx.pfx]; rfl
      simp only [List.cons_append, List.nil_append]
      rw [sse_dec_ld c N op _ h1 h2]
      mr_tac
      exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sse_mand])
        (by simp [sse_mand]) (by simp) _ _ _ rfl _
  | mem m =>
    cases s with
    | xmm sn =>
      obtain ⟨x, hx, h⟩ := bind_ok' h
      obtain ⟨hxe, hxn⟩ := xmmOf_ok hx
      cases hxe
      obtain ⟨r, hr, he⟩ := bind_ok' h
      have hrm := encodeRm_ok hr
      have hshape : (∃ n, Arg.mem m = .xmm n ∧ n < 16) ∨ ∃ m', Arg.mem m = .mem m' :=
        Or.inr ⟨m, rfl⟩
      have he' : withModRM (sse_pfx (decide (aw = .W32)) (sse_movP op).1 (sse_movP op).2.1) false [0x0F, (sse_movP op).2.2.2] { num := sn } r = .ok e := by
        cases op <;> exact he
      refine inv_modrm he' hrm rfl rfl rfl (by decide) (by decide) ?_ rfl (by simp) rfl ?_ ?_
      · intro m' hm; simp at hm; rw [hm]
      · exact sse_size _ _ _ _ 0 (by omega) (by cases op <;> decide)
      · intro c hctx dx ix hd hi N
        have h1 : c.pfx.opsize = (sse_movP op).1 := by rw [hctx.pfx]; rfl
        have h2 : c.pfx.rep = (sse_movP op).2.1 := by rw [hctx.pfx]; rfl
        simp only [List.cons_append, List.nil_append]
        rw [sse_dec_st c N op _ h1 h2]
        mr_tac
        exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sse_mand])
          (by simp [sse_mand]) (by simp) _ _ _ rfl _
    | _ => cases h
  | _ => cases h

/-- The packed and scalar SSE operations (`SseOp`), with their `66`, `F3` or `F2` prefix. -/
theorem inv_sseOp {bs : BranchSize} {mv : Bool} {op : SseOp} {w aw : Width} {lk rp nt : Bool}
    {d : Nat} {s : Arg Value} {e : Encoding}
    (hc : Checked ⟨.sseOp op, w, aw, lk, rp, nt, [.xmm d, s]⟩)
    (h : encodeBody bs ⟨.sseOp op, w, aw, lk, rp, nt, [.xmm d, s]⟩ mv = .ok e) :
    Inverse false ⟨.sseOp op, w, aw, lk, rp, nt, [.xmm d, s]⟩ e := by
  have hw := hc.sizeless rfl
  have hrp := hc.rep_false (by simp) (by simp)
  have hlk := sse_lock_false hc rfl
  have hnt := hc.nt_false (by simp) (by simp)
  simp only at hw hrp hlk hnt
  subst hw hrp hlk hnt
  simp only [encodeBody] at h
  obtain ⟨x, hx, h⟩ := bind_ok' h
  obtain ⟨hxe, hxn⟩ := xmmOf_ok hx
  cases hxe
  obtain ⟨s', hs', h⟩ := bind_ok' h
  obtain ⟨rfl, hshape⟩ := xmmRmOf_ok hs'
  obtain ⟨r, hr, he⟩ := bind_ok' h
  have hrm := encodeRm_ok hr
  have he' : withModRM (sse_pfx (decide (aw = .W32)) (sse_opP op).1 (sse_opP op).2.1) false
      [0x0F, (sse_opP op).2.2] { num := d } r = .ok e := by
    cases op <;> exact he
  refine inv_modrm he' hrm rfl rfl rfl (by decide) (by decide) ?_ rfl ?_ rfl ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · rcases hshape with ⟨_, rfl, _⟩ | ⟨_, rfl⟩ <;> simp
  · exact sse_size _ _ _ _ 0 (by omega) (by cases op <;> decide)
  · intro c hctx dx ix hd hi N
    have h1 : c.pfx.opsize = (sse_opP op).1 := by rw [hctx.pfx]; rfl
    have h2 : c.pfx.rep = (sse_opP op).2.1 := by rw [hctx.pfx]; rfl
    simp only [List.cons_append, List.nil_append]
    rw [sse_dec_op c N op _ h1 h2]
    mr_tac
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sse_mand])
      (by simp [sse_mand]) (by simp) _ _ _ rfl _

/-- `pshufd`. -/
theorem inv_pshufd {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {d : Nat} {s : Arg Value} {v : Value} {e : Encoding}
    (hc : Checked ⟨.pshufd, w, aw, lk, rp, nt, [.xmm d, s, .imm v]⟩)
    (h : encodeBody bs ⟨.pshufd, w, aw, lk, rp, nt, [.xmm d, s, .imm v]⟩ mv = .ok e) :
    Inverse false ⟨.pshufd, w, aw, lk, rp, nt, [.xmm d, s, .imm v]⟩ e := by
  have hw := hc.sizeless rfl
  have hrp := hc.rep_false (by simp) (by simp)
  have hlk := sse_lock_false hc rfl
  have hnt := hc.nt_false (by simp) (by simp)
  simp only at hw hrp hlk hnt
  subst hw hrp hlk hnt
  simp only [encodeBody] at h
  obtain ⟨x, hx, h⟩ := bind_ok' h
  obtain ⟨hxe, hxn⟩ := xmmOf_ok hx
  cases hxe
  obtain ⟨s', hs', h⟩ := bind_ok' h
  obtain ⟨rfl, hshape⟩ := xmmRmOf_ok hs'
  obtain ⟨r, hr, h⟩ := bind_ok' h
  obtain ⟨f, hf, he⟩ := bind_ok' h
  have hrm := encodeRm_ok hr
  obtain ⟨hf, hfs⟩ := immU8_ok hf
  have he' : withModRM (sse_pfx (decide (aw = .W32)) true none) false
      [0x0F, 0x70] { num := d } r f = .ok e := he
  refine inv_modrm he' hrm rfl rfl rfl (by decide) (by decide) ?_ rfl ?_ rfl ?_ ?_
  · intro m hm; simp at hm; exact hm.symm
  · intro v' hv' hs
    simp at hv'
    rcases hv' with hv' | hv'
    · rcases hshape with ⟨_, rfl, _⟩ | ⟨_, rfl⟩ <;> cases hv'
    · subst hv'; exact hf.sym hs
  · rw [hfs]; exact sse_size _ _ _ _ 1 (by omega) (by simp)
  · intro c hctx dx ix hd hi N
    have h1 : c.pfx.opsize = true := by rw [hctx.pfx]; rfl
    have h2 : c.pfx.rep = none := by rw [hctx.pfx]; rfl
    simp only [List.cons_append, List.nil_append]
    rw [sse_dec_pshufd c N _ h1 h2]
    mr_tac
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sse_mand])
      (by simp [sse_mand]) (by simp) _ _ _ rfl _

theorem sse_dec_7EF3_r (c : Ctx) (N : Nat) (md reg rm : Nat) (rest : List UInt8)
    (hp : c.pfx.opsize = false) (hr : c.pfx.rep = some .f3) (h1 : md = 3) (h2 : reg < 8)
    (h3 : rm < 8) :
    (decode1 c N).run (0x0F :: 0x7E :: ModRM.byte ⟨md, reg, rm⟩ :: rest) =
      (do
        let s ← rmXmm c ⟨md, reg, rm⟩
        done c sse_mand .movqXX .W64 [regXmm c ⟨md, reg, rm⟩, s]).run rest := by
  rw [sse_dec_7EF3 c N _ hp hr, StateT.run_bind, ModRM.read_byte _ _ _ (by omega) h2 h3,
    except_bind_ok]
  dsimp only
  simp only [h1, ↓reduceIte]

theorem sse_dec_7EF3_m (c : Ctx) (N : Nat) (md reg rm : Nat) (rest : List UInt8)
    (hp : c.pfx.opsize = false) (hr : c.pfx.rep = some .f3) (h1 : md < 3) (h2 : reg < 8)
    (h3 : rm < 8) :
    (decode1 c N).run (0x0F :: 0x7E :: ModRM.byte ⟨md, reg, rm⟩ :: rest) =
      (do
        let s ← rmMem c ⟨md, reg, rm⟩
        done c sse_mand .movdIn .W64 [regXmm c ⟨md, reg, rm⟩, s]).run rest := by
  rw [sse_dec_7EF3 c N _ hp hr, StateT.run_bind, ModRM.read_byte _ _ _ (by omega) h2 h3,
    except_bind_ok]
  dsimp only
  simp only [show ¬md = 3 by omega, ↓reduceIte]

theorem sse_dec_D6_m (c : Ctx) (N : Nat) (md reg rm : Nat) (rest : List UInt8)
    (hp : c.pfx.opsize = true) (hr : c.pfx.rep = none) (h1 : md < 3) (h2 : reg < 8)
    (h3 : rm < 8) :
    (decode1 c N).run (0x0F :: 0xD6 :: ModRM.byte ⟨md, reg, rm⟩ :: rest) =
      (do
        let s ← rmMem c ⟨md, reg, rm⟩
        done c sse_mand .movdOut .W64 [s, regXmm c ⟨md, reg, rm⟩]).run rest := by
  rw [sse_dec_D6 c N _ hp hr, StateT.run_bind, ModRM.read_byte _ _ _ (by omega) h2 h3,
    except_bind_ok]
  dsimp only
  simp only [show ¬md = 3 by omega, ↓reduceIte]

theorem sse_w {c : Ctx} {w : Width} (hw : w = .W32 ∨ w = .W64) (h : c.w = (sizeBits w).2) :
    (if c.w then Width.W64 else .W32) = w := by
  rcases hw with rfl | rfl <;> simp [h, sizeBits]

theorem sse_unless {w : Width} {err : EncodeError} {u : Unit}
    (h : (if w = .W32 ∨ w = .W64 then pure () else throw err : Except EncodeError Unit) = .ok u) :
    w = .W32 ∨ w = .W64 := by
  split at h
  · assumption
  · cases h

/-- `movq xmm, xmm` (`F3 0F 7E`). -/
theorem inv_movqXX {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {d s : Nat} {e : Encoding}
    (hc : Checked ⟨.movqXX, w, aw, lk, rp, nt, [.xmm d, .xmm s]⟩)
    (h : encodeBody bs ⟨.movqXX, w, aw, lk, rp, nt, [.xmm d, .xmm s]⟩ mv = .ok e) :
    Inverse false ⟨.movqXX, w, aw, lk, rp, nt, [.xmm d, .xmm s]⟩ e := by
  have hw := hc.sizeless rfl
  have hrp := hc.rep_false (by simp) (by simp)
  have hlk := sse_lock_false hc rfl
  have hnt := hc.nt_false (by simp) (by simp)
  simp only at hw hrp hlk hnt
  subst hw hrp hlk hnt
  simp only [encodeBody] at h
  obtain ⟨x, hx, h⟩ := bind_ok' h
  obtain ⟨hxe, hxn⟩ := xmmOf_ok hx
  cases hxe
  obtain ⟨y, hy, h⟩ := bind_ok' h
  obtain ⟨hye, hyn⟩ := xmmOf_ok hy
  cases hye
  obtain ⟨r, hr, he⟩ := bind_ok' h
  have hrm := encodeRm_ok hr
  have hshape : (∃ n, (Arg.xmm s : Arg Value) = .xmm n ∧ n < 16) ∨ ∃ m', (Arg.xmm s : Arg Value) = .mem m' :=
    Or.inl ⟨s, rfl, hyn⟩
  have hmd : r.md = 3 := by rw [hrm.xmm s rfl]; rfl
  have he' : withModRM (sse_pfx (decide (aw = .W32)) false (some .f3)) false
      [0x0F, 0x7E] { num := d } r = .ok e := he
  refine inv_modrm he' hrm rfl rfl rfl (by decide) (by decide) ?_ rfl (by simp) rfl ?_ ?_
  · intro m hm; simp at hm
  · exact sse_size _ _ _ _ 0 (by omega) (by simp)
  · intro c hctx dx ix hd hi N
    have h1 : c.pfx.opsize = false := by rw [hctx.pfx]; rfl
    have h2 : c.pfx.rep = some .f3 := by rw [hctx.pfx]; rfl
    simp only [List.cons_append, List.nil_append]
    rw [sse_dec_7EF3_r c N _ _ _ _ h1 h2 hmd (Nat.mod_lt _ (by decide)) hrm.rm]
    rw [StateT.run_bind, rmXmm_read hrm hshape hctx.rmc _ dx hd _ _ rfl, except_bind_ok]
    dsimp only
    rw [regXmm_num c _ hxn _ _ hctx.r]
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sse_mand])
      (by simp [sse_mand]) (by simp) _ _ _ rfl _

/-- `movd`/`movq` into an xmm register (`66 [REX.W] 0F 6E`, `F3 0F 7E`). -/
theorem inv_movdIn {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {d : Nat} {src : Arg Value} {e : Encoding}
    (hc : Checked ⟨.movdIn, w, aw, lk, rp, nt, [.xmm d, src]⟩)
    (h : encodeBody bs ⟨.movdIn, w, aw, lk, rp, nt, [.xmm d, src]⟩ mv = .ok e) :
    Inverse false ⟨.movdIn, w, aw, lk, rp, nt, [.xmm d, src]⟩ e := by
  have hrp := hc.rep_false (by simp) (by simp)
  have hlk := sse_lock_false hc rfl
  have hnt := hc.nt_false (by simp) (by simp)
  simp only at hrp hlk hnt
  subst hrp hlk hnt
  simp only [encodeBody] at h
  split at h
  case isFalse => cases h
  rename_i hw
  obtain ⟨x, hx, h⟩ := bind_ok' h
  obtain ⟨hxe, hxn⟩ := xmmOf_ok hx
  cases hxe
  cases src with
  | mem m =>
    have hshape : (∃ y, (Arg.mem m : Arg Value) = .reg y ∧ y.w = w) ∨
        ∃ m', (Arg.mem m : Arg Value) = .mem m' := Or.inr ⟨m, rfl⟩
    rcases hw with rfl | rfl
    · simp only [reduceCtorEq, ite_false] at h
      obtain ⟨r, hr, he⟩ := bind_ok' h
      have hrm := encodeRm_ok hr
      have he' : withModRM (sse_pfx (decide (aw = .W32)) true none) false
          [0x0F, 0x6E] { num := d } r = .ok e := he
      refine inv_modrm he' hrm rfl rfl rfl (by decide) (by decide) ?_ rfl (by simp) rfl ?_ ?_
      · intro m' hm; simp at hm; rw [hm]
      · exact sse_size _ _ _ _ 0 (by omega) (by simp)
      · intro c hctx dx ix hd hi N
        have h1 : c.pfx.opsize = true := by rw [hctx.pfx]; rfl
        have h2 : c.pfx.rep = none := by rw [hctx.pfx]; rfl
        have h3 : (if c.w then Width.W64 else .W32) = .W32 := by simp [hctx.w]
        simp only [List.cons_append, List.nil_append]
        rw [sse_dec_6E c N _ h1 h2, h3]
        mr_tac
        exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sse_mand])
          (by simp [sse_mand]) (by simp) _ _ _ rfl _
    · simp only [ite_true] at h
      obtain ⟨r, hr, he⟩ := bind_ok' h
      have hrm := encodeRm_ok hr
      have hmd : r.md < 3 := (hrm.mem m rfl).md
      have he' : withModRM (sse_pfx (decide (aw = .W32)) false (some .f3)) false
          [0x0F, 0x7E] { num := d } r = .ok e := he
      refine inv_modrm he' hrm rfl rfl rfl (by decide) (by decide) ?_ rfl (by simp) rfl ?_ ?_
      · intro m' hm; simp at hm; rw [hm]
      · exact sse_size _ _ _ _ 0 (by omega) (by simp)
      · intro c hctx dx ix hd hi N
        have h1 : c.pfx.opsize = false := by rw [hctx.pfx]; rfl
        have h2 : c.pfx.rep = some .f3 := by rw [hctx.pfx]; rfl
        simp only [List.cons_append, List.nil_append]
        rw [sse_dec_7EF3_m c N _ _ _ _ h1 h2 hmd (Nat.mod_lt _ (by decide)) hrm.rm]
        rw [StateT.run_bind, rmMem_read hrm hctx.rmc _ dx hd _ _ rfl, except_bind_ok]
        dsimp only
        rw [regXmm_num c _ hxn _ _ hctx.r]
        exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sse_mand])
          (by simp [sse_mand]) (by simp) _ _ _ rfl _
  | reg y =>
    obtain ⟨y', hy, h⟩ := bind_ok' h
    obtain ⟨r, hr, he⟩ := bind_ok' h
    obtain ⟨rfl, hshape⟩ := rmOf_ok hy
    have hrm := encodeRm_ok hr
    have he' : withModRM (sse_pfx (decide (aw = .W32)) true none) (sizeBits w).2
        [0x0F, 0x6E] { num := d } r = .ok e := he
    refine inv_modrm he' hrm rfl rfl rfl (by decide) (by decide) ?_ rfl ?_ rfl ?_ ?_
    · intro m' hm; simp at hm
    · intro v hv; simp at hv
    · exact sse_size _ _ _ _ 0 (by omega) (by simp)
    · intro c hctx dx ix hd hi N
      have h1 : c.pfx.opsize = true := by rw [hctx.pfx]; rfl
      have h2 : c.pfx.rep = none := by rw [hctx.pfx]; rfl
      simp only [List.cons_append, List.nil_append]
      rw [sse_dec_6E c N _ h1 h2, sse_w hw hctx.w]
      mr_tac
      exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sse_mand])
        (by simp [sse_mand]) (by simp) _ _ _ rfl _
  | xmm y =>
    obtain ⟨y', hy, -⟩ := bind_ok' h
    cases hy
  | imm y =>
    obtain ⟨y', hy, -⟩ := bind_ok' h
    cases hy

/-- `movd`/`movq` out of an xmm register (`66 [REX.W] 0F 7E`, `66 0F D6`). -/
theorem inv_movdOut {bs : BranchSize} {mv : Bool} {w aw : Width} {lk rp nt : Bool}
    {dst : Arg Value} {s : Nat} {e : Encoding}
    (hc : Checked ⟨.movdOut, w, aw, lk, rp, nt, [dst, .xmm s]⟩)
    (h : encodeBody bs ⟨.movdOut, w, aw, lk, rp, nt, [dst, .xmm s]⟩ mv = .ok e) :
    Inverse false ⟨.movdOut, w, aw, lk, rp, nt, [dst, .xmm s]⟩ e := by
  have hrp := hc.rep_false (by simp) (by simp)
  have hlk := sse_lock_false hc rfl
  have hnt := hc.nt_false (by simp) (by simp)
  simp only at hrp hlk hnt
  subst hrp hlk hnt
  simp only [encodeBody] at h
  split at h
  case isFalse => cases h
  rename_i hw
  obtain ⟨x, hx, h⟩ := bind_ok' h
  obtain ⟨hxe, hxn⟩ := xmmOf_ok hx
  cases hxe
  cases dst with
  | mem m =>
    have hshape : (∃ y, (Arg.mem m : Arg Value) = .reg y ∧ y.w = w) ∨
        ∃ m', (Arg.mem m : Arg Value) = .mem m' := Or.inr ⟨m, rfl⟩
    rcases hw with rfl | rfl
    · simp only [reduceCtorEq, ite_false] at h
      obtain ⟨r, hr, he⟩ := bind_ok' h
      have hrm := encodeRm_ok hr
      have he' : withModRM (sse_pfx (decide (aw = .W32)) true none) false
          [0x0F, 0x7E] { num := s } r = .ok e := he
      refine inv_modrm he' hrm rfl rfl rfl (by decide) (by decide) ?_ rfl (by simp) rfl ?_ ?_
      · intro m' hm; simp at hm; rw [hm]
      · exact sse_size _ _ _ _ 0 (by omega) (by simp)
      · intro c hctx dx ix hd hi N
        have h1 : c.pfx.opsize = true := by rw [hctx.pfx]; rfl
        have h2 : c.pfx.rep = none := by rw [hctx.pfx]; rfl
        have h3 : (if c.w then Width.W64 else .W32) = .W32 := by simp [hctx.w]
        simp only [List.cons_append, List.nil_append]
        rw [sse_dec_7E66 c N _ h1 h2, h3]
        mr_tac
        exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sse_mand])
          (by simp [sse_mand]) (by simp) _ _ _ rfl _
    · simp only [ite_true] at h
      obtain ⟨r, hr, he⟩ := bind_ok' h
      have hrm := encodeRm_ok hr
      have hmd : r.md < 3 := (hrm.mem m rfl).md
      have he' : withModRM (sse_pfx (decide (aw = .W32)) true none) false
          [0x0F, 0xD6] { num := s } r = .ok e := he
      refine inv_modrm he' hrm rfl rfl rfl (by decide) (by decide) ?_ rfl (by simp) rfl ?_ ?_
      · intro m' hm; simp at hm; rw [hm]
      · exact sse_size _ _ _ _ 0 (by omega) (by simp)
      · intro c hctx dx ix hd hi N
        have h1 : c.pfx.opsize = true := by rw [hctx.pfx]; rfl
        have h2 : c.pfx.rep = none := by rw [hctx.pfx]; rfl
        simp only [List.cons_append, List.nil_append]
        rw [sse_dec_D6_m c N _ _ _ _ h1 h2 hmd (Nat.mod_lt _ (by decide)) hrm.rm]
        rw [StateT.run_bind, rmMem_read hrm hctx.rmc _ dx hd _ _ rfl, except_bind_ok]
        dsimp only
        rw [regXmm_num c _ hxn _ _ hctx.r]
        exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sse_mand])
          (by simp [sse_mand]) (by simp) _ _ _ rfl _
  | reg y =>
    obtain ⟨y', hy, h⟩ := bind_ok' h
    obtain ⟨r, hr, he⟩ := bind_ok' h
    obtain ⟨rfl, hshape⟩ := rmOf_ok hy
    have hrm := encodeRm_ok hr
    have he' : withModRM (sse_pfx (decide (aw = .W32)) true none) (sizeBits w).2
        [0x0F, 0x7E] { num := s } r = .ok e := he
    refine inv_modrm he' hrm rfl rfl rfl (by decide) (by decide) ?_ rfl ?_ rfl ?_ ?_
    · intro m' hm; simp at hm
    · intro v hv; simp at hv
    · exact sse_size _ _ _ _ 0 (by omega) (by simp)
    · intro c hctx dx ix hd hi N
      have h1 : c.pfx.opsize = true := by rw [hctx.pfx]; rfl
      have h2 : c.pfx.rep = none := by rw [hctx.pfx]; rfl
      simp only [List.cons_append, List.nil_append]
      rw [sse_dec_7E66 c N _ h1 h2, sse_w hw hctx.w]
      mr_tac
      exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sse_mand])
        (by simp [sse_mand]) (by simp) _ _ _ rfl _
  | xmm y =>
    obtain ⟨y', hy, -⟩ := bind_ok' h
    cases hy
  | imm y =>
    obtain ⟨y', hy, -⟩ := bind_ok' h
    cases hy

/-! ## Conversions between integers and scalars -/

/-- The mandatory prefix of a conversion: `F3` for the `ss` forms, `F2` for the `sd` forms. -/
def cvt_rep : Mnem → Option RepPfx
  | .cvtsi2ss | .cvttss2si => some .f3
  | _ => some .f2

theorem sse_dec_2A (c : Ctx) (N : Nat) (mn : Mnem) (rest : List UInt8)
    (hm : mn = .cvtsi2ss ∨ mn = .cvtsi2sd)
    (hp : c.pfx.opsize = false) (hr : c.pfx.rep = cvt_rep mn) :
    (decode1 c N).run (0x0F :: 0x2A :: rest) =
      (do
        let m ← ModRM.read
        let s ← rmGpr c (if c.w then Width.W64 else .W32) m
        done c { sse_mand with w := true } mn (if c.w then Width.W64 else .W32)
          [regXmm c m, s]).run rest := by
  obtain ⟨⟨seg, a, os, l, rp, cs, e66, nt⟩, rex⟩ := c
  simp only at hp hr; subst hp hr
  rcases hm with rfl | rfl <;> rfl

theorem sse_dec_2C (c : Ctx) (N : Nat) (mn : Mnem) (rest : List UInt8)
    (hm : mn = .cvttss2si ∨ mn = .cvttsd2si)
    (hp : c.pfx.opsize = false) (hr : c.pfx.rep = cvt_rep mn) :
    (decode1 c N).run (0x0F :: 0x2C :: rest) =
      (do
        let m ← ModRM.read
        let s ← rmXmm c m
        done c { sse_mand with w := true } mn (if c.w then Width.W64 else .W32)
          [regGpr c (if c.w then Width.W64 else .W32) m, s]).run rest := by
  obtain ⟨⟨seg, a, os, l, rp, cs, e66, nt⟩, rex⟩ := c
  simp only at hp hr; subst hp hr
  rcases hm with rfl | rfl <;> rfl

/-- `cvtsi2ss`/`cvtsi2sd xmm, r/m32|64` (`F3`/`F2 [REX.W] 0F 2A`). -/
theorem inv_cvtsi2s {bs : BranchSize} {mv : Bool} {mn : Mnem} {w aw : Width} {lk rp nt : Bool}
    {d : Nat} {src : Arg Value} {e : Encoding} (hm : mn = .cvtsi2ss ∨ mn = .cvtsi2sd)
    (hc : Checked ⟨mn, w, aw, lk, rp, nt, [.xmm d, src]⟩)
    (h : encodeBody bs ⟨mn, w, aw, lk, rp, nt, [.xmm d, src]⟩ mv = .ok e) :
    Inverse false ⟨mn, w, aw, lk, rp, nt, [.xmm d, src]⟩ e := by
  have hrp := hc.rep_false (by rcases hm with rfl | rfl <;> simp) (by rcases hm with rfl | rfl <;> simp)
  have hlk := sse_lock_false hc (by rcases hm with rfl | rfl <;> rfl)
  have hnt := hc.nt_false (by rcases hm with rfl | rfl <;> simp) (by rcases hm with rfl | rfl <;> simp)
  simp only at hrp hlk hnt
  subst hrp hlk hnt
  have hw : w = .W32 ∨ w = .W64 := by
    cases w
    case W32 | W64 => simp
    all_goals (rcases hm with rfl | rfl <;> (simp only [encodeBody] at h; cases h))
  have h' : (do
      let x ← xmmOf (.xmm d)
      let src ← rmOf w src
      let r ← encodeRm aw src
      withModRM (sse_pfx (decide (aw = .W32)) false (cvt_rep mn)) (sizeBits w).2 [0x0F, 0x2A]
        { num := x } r :
      Except EncodeError Encoding) = .ok e := by
    simp only [encodeBody] at h
    rcases hw with rfl | rfl <;> rcases hm with rfl | rfl <;> exact h
  clear h
  obtain ⟨x, hx, h⟩ := bind_ok' h'
  obtain ⟨hxe, hxn⟩ := xmmOf_ok hx
  cases hxe
  obtain ⟨src', hsrc, h⟩ := bind_ok' h
  obtain ⟨r, hr, he⟩ := bind_ok' h
  obtain ⟨rfl, hshape⟩ := rmOf_ok hsrc
  have hrm := encodeRm_ok hr
  refine inv_modrm he hrm rfl rfl rfl (by decide) (by decide) ?_ rfl ?_ rfl ?_ ?_
  · intro m hm'; simp at hm'; exact hm'.symm
  · rcases hshape with ⟨x, rfl, -⟩ | ⟨m, rfl⟩ <;> simp
  · exact sse_size _ _ _ _ 0 (by omega) (by simp)
  · intro c hctx dx ix hd hi N
    have h1 : c.pfx.opsize = false := by rw [hctx.pfx]; rfl
    have h2 : c.pfx.rep = cvt_rep mn := by rw [hctx.pfx]; rfl
    simp only [List.cons_append, List.nil_append]
    rw [sse_dec_2A c N mn _ hm h1 h2, sse_w hw hctx.w]
    mr_tac
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sse_mand])
      (by simp [sse_mand]) (by simp) _ _ _ rfl _

/-- `cvttss2si`/`cvttsd2si r32|64, xmm/m` (`F3`/`F2 [REX.W] 0F 2C`). -/
theorem inv_cvtts2si {bs : BranchSize} {mv : Bool} {mn : Mnem} {w aw : Width} {lk rp nt : Bool}
    {d : RegW} {src : Arg Value} {e : Encoding} (hm : mn = .cvttss2si ∨ mn = .cvttsd2si)
    (hc : Checked ⟨mn, w, aw, lk, rp, nt, [.reg d, src]⟩)
    (h : encodeBody bs ⟨mn, w, aw, lk, rp, nt, [.reg d, src]⟩ mv = .ok e) :
    Inverse false ⟨mn, w, aw, lk, rp, nt, [.reg d, src]⟩ e := by
  have hrp := hc.rep_false (by rcases hm with rfl | rfl <;> simp) (by rcases hm with rfl | rfl <;> simp)
  have hlk := sse_lock_false hc (by rcases hm with rfl | rfl <;> rfl)
  have hnt := hc.nt_false (by rcases hm with rfl | rfl <;> simp) (by rcases hm with rfl | rfl <;> simp)
  simp only at hrp hlk hnt
  subst hrp hlk hnt
  have hw : w = .W32 ∨ w = .W64 := by
    cases w
    case W32 | W64 => simp
    all_goals (rcases hm with rfl | rfl <;> (simp only [encodeBody] at h; cases h))
  have h' : (do
      let d' ← gprOf w (.reg d)
      let src ← xmmRmOf src
      let r ← encodeRm aw src
      withModRM (sse_pfx (decide (aw = .W32)) false (cvt_rep mn)) (sizeBits w).2 [0x0F, 0x2C]
        (.ofReg d') r :
      Except EncodeError Encoding) = .ok e := by
    simp only [encodeBody] at h
    rcases hw with rfl | rfl <;> rcases hm with rfl | rfl <;> exact h
  clear h
  obtain ⟨d', hs, h⟩ := bind_ok' h'
  obtain ⟨hs, hsw⟩ := gprOf_ok hs
  cases hs
  obtain ⟨src', hsrc, h⟩ := bind_ok' h
  obtain ⟨r, hr, he⟩ := bind_ok' h
  obtain ⟨rfl, hshape⟩ := xmmRmOf_ok hsrc
  have hrm := encodeRm_ok hr
  refine inv_modrm he hrm rfl rfl rfl (by decide) (by decide) ?_ rfl ?_ rfl ?_ ?_
  · intro m hm'; simp at hm'; exact hm'.symm
  · rcases hshape with ⟨_, rfl, _⟩ | ⟨_, rfl⟩ <;> simp
  · exact sse_size _ _ _ _ 0 (by omega) (by simp)
  · intro c hctx dx ix hd hi N
    have h1 : c.pfx.opsize = false := by rw [hctx.pfx]; rfl
    have h2 : c.pfx.rep = cvt_rep mn := by rw [hctx.pfx]; rfl
    simp only [List.cons_append, List.nil_append]
    rw [sse_dec_2C c N mn _ hm h1 h2, sse_w hw hctx.w]
    mr_tac
    exact done_modrm hc hctx hrm (by simp) rfl rfl rfl rfl rfl (by simp [sse_mand])
      (by simp [sse_mand]) (by simp) _ _ _ rfl _

end X86Asm.Decode
