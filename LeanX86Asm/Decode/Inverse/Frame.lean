/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm.Decode.Inverse.Operand

/-!
# The inverse theorem: instruction frames

The parts every family shares:

* `Checked n`: what `encodeChecks` guarantees;
* `withModRM_ok`, `withOpReg_ok`: the encodings with a ModRM byte and with the register in the
  opcode, and the decoding context they give (`ctx_rexOf`);
* `decode_frame`: `decodeCore` of an encoding reads its prefixes and REX and continues at the
  opcode;
* `done_fill`: the decoder's final checks pass, and give `n` back.
-/

namespace LeanX86Asm.Decode

open LeanX86Asm.Encode

/-! ## The instruction-wide checks -/

/-- What `encodeChecks` guarantees. -/
structure Checked (n : NormInstr Value) : Prop where
  addr : n.addr = .W64 ∨ n.addr = .W32
  addr32 : n.addr = .W32 → (n.hasMem || n.mnem.usesAddrSize) = true
  sizeless : n.mnem.sizeless = true → n.size = .W64
  rep : n.rep = true → n.mnem = .movs ∨ n.mnem = .stos
  oneMem : (n.args.filter Arg.isMem).length ≤ 1
  lock : n.lock = true → n.mnem.lockable = true ∧ (n.args.head?.map Arg.isMem).getD false = true
  notrack : n.notrackOk = true

theorem encodeChecks_ok {n : NormInstr Value} (h : encodeChecks n = .ok ()) : Checked n := by
  unfold encodeChecks at h
  split at h; · cases h
  rename_i c1
  split at h; · cases h
  rename_i c2
  split at h; · cases h
  rename_i c3
  split at h; · cases h
  rename_i c4
  split at h; · cases h
  rename_i c5
  split at h; · cases h
  rename_i c6
  split at h; · cases h
  rename_i c7
  split at h; · cases h
  rename_i c8
  refine ⟨Classical.not_not.mp c1, ?_, ?_, ?_, by omega, ?_, by simpa using c8⟩
  · intro h32
    cases hb : (n.hasMem || n.mnem.usesAddrSize)
    · exact absurd ⟨h32, by simp [hb]⟩ c2
    · rfl
  · intro hs; exact Decidable.byContradiction fun hn => c3 ⟨hs, hn⟩
  · intro hr; exact Decidable.byContradiction fun hn => c4 ⟨hr, hn⟩
  · intro hl
    refine ⟨?_, ?_⟩
    · cases hb : n.mnem.lockable
      · exact absurd ⟨hl, by simp [hb]⟩ c6
      · rfl
    · cases hb : (n.args.head?.map Arg.isMem).getD false
      · exact absurd ⟨hl, by simp [hb]⟩ c7
      · rfl

/-! ## Filling preserves the shape -/

theorem Arg.isMem_fill (dv iv : Value → Int) (a : Arg Value) : (a.fill dv iv).isMem = a.isMem := by
  cases a <;> rfl

theorem Arg.isImm_fill (dv iv : Value → Int) (a : Arg Value) : (a.fill dv iv).isImm = a.isImm := by
  cases a <;> rfl

theorem Arg.hasSeg_fill (dv iv : Value → Int) (a : Arg Value) : (a.fill dv iv).hasSeg = a.hasSeg := by
  cases a <;> rfl

/-! ## The final checks of the decoder -/

theorem done_fill (n : NormInstr Value) (hc : Checked n) (c : Ctx) (u : Uses) (dv iv : Value → Int)
    (args : List (Arg Int)) (hargs : args = n.args.map (Arg.fill dv iv))
    (haddr : c.pfx.addr32 = decide (n.addr = .W32)) (hlock : c.pfx.lock = n.lock)
    (hnt : c.pfx.notrack = n.notrack) (hcs : c.pfx.cs = false) (h66 : c.pfx.extra66 = 0)
    (hseg : c.pfx.seg.isSome = true → n.hasMem = true)
    (h1 : c.pfx.opsize = true → u.opsize = true) (h2 : c.pfx.rep.isSome = true → u.rep = true)
    (h3 : c.w = true → u.w = true) (s : List UInt8) :
    (done c u n.mnem n.size args n.rep).run s = .ok (n.fill dv iv, s) := by
  subst hargs
  have hm : NormInstr.hasMem (⟨n.mnem, n.size, c.aw, c.pfx.lock, n.rep, c.pfx.notrack,
      n.args.map (Arg.fill dv iv)⟩ : NormInstr Int) = n.hasMem := by
    simp only [NormInstr.hasMem, List.any_map]
    congr 1; funext a; cases a <;> rfl
  have hnt' : NormInstr.notrackOk (⟨n.mnem, n.size, c.aw, c.pfx.lock, n.rep, c.pfx.notrack,
      n.args.map (Arg.fill dv iv)⟩ : NormInstr Int) = true := by
    have := hc.notrack
    simp only [NormInstr.notrackOk, List.any_map, hnt] at this ⊢
    have e1 : (Arg.isImm ∘ Arg.fill dv iv) = Arg.isImm := by funext a; cases a <;> rfl
    have e2 : (Arg.hasSeg ∘ Arg.fill dv iv) = Arg.hasSeg := by funext a; cases a <;> rfl
    rw [e1, e2]; exact this
  have haw : c.aw = n.addr := by
    simp only [Ctx.aw, haddr]
    rcases hc.addr with h | h <;> rw [h] <;> rfl
  have hhead : ((n.args.map (Arg.fill dv iv)).head?.map Arg.isMem).getD false =
      (n.args.head?.map Arg.isMem).getD false := by
    cases n.args <;> simp [Arg.isMem_fill]
  have c1 : ¬(c.pfx.opsize = true ∧ (!u.opsize) = true) := by
    intro ⟨a, b⟩; simp [h1 a] at b
  have c2 : ¬(c.pfx.rep.isSome = true ∧ (!u.rep) = true) := by
    intro ⟨a, b⟩; simp [h2 a] at b
  have c3 : ¬(c.w = true ∧ (!u.w) = true) := by
    intro ⟨a, b⟩; simp [h3 a] at b
  have c4 : ¬(c.pfx.addr32 = true ∧ (!(n.hasMem || n.mnem.usesAddrSize)) = true) := by
    intro ⟨a, b⟩
    rw [haddr] at a
    simp [hc.addr32 (of_decide_eq_true a)] at b
  have c5 : ¬(c.pfx.seg.isSome = true ∧ (!n.hasMem) = true) := by
    intro ⟨a, b⟩; simp [hseg a] at b
  have c8 : ¬(c.pfx.lock = true ∧ (!(n.mnem.lockable &&
      (n.args.head?.map Arg.isMem).getD false)) = true) := by
    intro ⟨a, b⟩
    rw [hlock] at a
    obtain ⟨l1, l2⟩ := hc.lock a
    simp [l1, l2] at b
  unfold done
  simp only [hm, hnt', hhead, hcs, h66, c1, c2, c3, c4, c5, c8, ite_false, Bool.false_or,
    bne_self_eq_false, Bool.false_eq_true, false_and, Bool.not_true, StateT.run_pure]
  simp only [NormInstr.fill, haw, hlock, hnt]
  rfl


/-! ## REX and the decoding context -/

theorem rexOf_ok {w r x b needs high : Bool} {rex : Option Rex}
    (h : rexOf w r x b needs high = .ok rex) :
    rex.any (·.w) = w ∧ rex.any (·.r) = r ∧ rex.any (·.x) = x ∧ rex.any (·.b) = b ∧
      (needs = true → rex.isSome = true) ∧ (high = true → rex.isSome = false) ∧
      rex.isSome = (w || r || x || b || needs) := by
  unfold rexOf at h
  split at h
  · rename_i hc
    split at h
    · cases h
    · rename_i hh
      simp only [Except.ok.injEq] at h; subst h
      simp only [Option.any_some, Option.isSome_some, hc, imp_self, true_and]
      simp_all
  · rename_i hc
    simp only [Except.ok.injEq] at h; subst h
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
    simp [h1, h2, h3, h4, h5]

/-- The decoding context of an encoding. -/
def _root_.LeanX86Asm.Encode.Encoding.ctx (e : Encoding) : Ctx := ⟨e.pfx, e.rex⟩

/-- The relaxable GOT relocations of `withModRM`. -/
def gotFix (opsize : Bool) (opcode : List UInt8) (reg : Nat) (rex : Option Rex) : Field → Field
  | .sym .gotpcrel s k a =>
    if gotRelaxable opsize opcode (reg % 8) then
      .sym (if rex.isSome then .rexGotpcrelx else .gotpcrelx) s k a
    else .sym .gotpcrel s k a
  | d => d

theorem gotFix_size {o op r rex} (f : Field) : (gotFix o op r rex f).size = f.size := by
  unfold gotFix; split
  · split <;> (try split) <;> rfl
  · rfl

theorem gotFix_dispVal {o op r rex} (f : Field) (x : Int) :
    dispVal (gotFix o op r rex f) x = dispVal f x := by
  funext v; cases v <;> simp [dispVal, gotFix_size]

theorem gotFix_holds {o op r rex} {f : Field} {x : Int} :
    (gotFix o op r rex f).Holds x ↔ f.Holds x := by
  unfold gotFix; split
  · have hs : ∀ kind s k a x, (Field.sym kind s k a).Holds x := fun _ _ _ _ _ _ _ h => by cases h
    split <;> (try split) <;> exact ⟨fun _ => hs _ _ _ _ _, fun _ => hs _ _ _ _ _⟩
  · exact Iff.rfl

theorem gotFix_symIn {o op r rex} {v : Value} {f : Field} (h : SymIn v f) :
    SymIn v (gotFix o op r rex f) := by
  obtain ⟨kind, s, k, a, rfl, rfl, hp⟩ := h
  unfold gotFix; split
  · rename_i heq
    cases heq
    split
    · split
      · exact ⟨.rexGotpcrelx, s, k, a, rfl, rfl, hp⟩
      · exact ⟨.gotpcrelx, s, k, a, rfl, rfl, hp⟩
    · exact ⟨.gotpcrel, s, k, a, rfl, rfl, hp⟩
  · exact ⟨kind, s, k, a, rfl, rfl, hp⟩

theorem withModRM_ok {pfx rexW opcode reg rm imm e}
    (h : withModRM pfx rexW opcode reg rm imm = .ok e) :
    ∃ rex, rexOf rexW (8 ≤ reg.num) rm.rexX rm.rexB (reg.needsRex || rm.needsRex)
        (reg.highByte || rm.highByte) = .ok rex ∧
      e = { pfx := { pfx with seg := rm.seg }, rex, opcode,
            modrm := some ⟨rm.md, reg.num % 8, rm.rm⟩, sib := rm.sib,
            disp := gotFix pfx.opsize opcode reg.num rex rm.disp, imm } := by
  unfold withModRM at h
  simp only [bind_eq_ok, pure_eq_ok] at h
  obtain ⟨rex, hrex, rfl⟩ := h
  refine ⟨rex, hrex, ?_⟩
  congr 1
  unfold gotFix
  split <;> simp_all

theorem withOpReg_ok {pfx rexW opcode last r imm e}
    (h : withOpReg pfx rexW opcode last r imm = .ok e) :
    ∃ rex, rexOf rexW false false (8 ≤ r.num) r.needsRex r.highByte = .ok rex ∧
      e = { pfx, rex, opcode := opcode ++ [last + UInt8.ofNat (r.num % 8)], imm } := by
  unfold withOpReg at h
  simp only [bind_eq_ok, pure_eq_ok] at h
  obtain ⟨rex, hrex, rfl⟩ := h
  exact ⟨rex, hrex, rfl⟩

/-! ## From the bytes to the opcode -/

/-- Decoding an encoding reads its prefixes and REX prefix and continues at the opcode, with the
encoding's context. -/
theorem decodes_of {n : NormInstr Value} {e : Encoding} (o : UInt8) (ops : List UInt8)
    (hop : e.opcode = o :: ops) (hcs : e.pfx.cs = false) (h66 : e.pfx.extra66 = 0)
    (ho : isPfx o.toNat = false) (hr : ¬(0x40 ≤ o.toNat ∧ o.toNat < 0x50))
    (H : ∀ dx ix, e.disp.Holds dx → e.imm.Holds ix → ∀ N,
      (decode1 e.ctx N).run (o :: (ops ++ (e.modrm.map ModRM.byte).toList ++
          (e.sib.map Sib.byte).toList ++ (leBytes e.disp.size dx ++ leBytes e.imm.size ix))) =
        .ok (n.fill (dispVal e.disp dx) (immVal (immKind n.mnem n.size) e.imm ix), [])) :
    Decodes n e := by
  intro dx ix hd hi
  have e1 : e.head ++ leBytes e.disp.size dx ++ leBytes e.imm.size ix =
      e.pfx.bytes ++ (e.rex.map Rex.byte).toList ++ o :: (ops ++ (e.modrm.map ModRM.byte).toList ++
        (e.sib.map Sib.byte).toList ++ (leBytes e.disp.size dx ++ leBytes e.imm.size ix)) := by
    simp [Encoding.head, hop]
  rw [e1, decodeCore_split _ _ _ _ hcs h66 ho hr]
  simp only [Encoding.ctx] at H
  rw [H dx ix hd hi]
  show Except.ok _ = _
  congr 2
  rw [← e1]
  simp [Encoding.size, leBytes_length]; omega


/-! ## Instructions with a ModRM byte -/

/-- The two halves of the inverse for one instruction and its encoding, and the length bound. -/
structure Inverse (wide : Bool) (n : NormInstr Value) (e : Encoding) : Prop where
  decodes : Decodes n e
  fields : FieldsOK wide n e
  size : e.size ≤ 15

theorem Prefixes.bytes_length (p : Prefixes) : p.bytes.length =
    (if p.seg.isSome then 1 else 0) + (if p.notrack then 1 else 0) + (if p.addr32 then 1 else 0) +
      (if p.opsize then 1 else 0) + p.extra66 + (if p.cs then 1 else 0) + (if p.lock then 1 else 0) +
      (if p.rep.isSome then 1 else 0) := by
  obtain ⟨seg, addr32, opsize, lock, rep, cs, extra66, notrack⟩ := p
  cases seg <;> cases addr32 <;> cases opsize <;> cases lock <;> cases rep <;> cases cs <;>
    cases notrack <;> simp [Prefixes.bytes] <;> omega

/-- The decoding context of a ModRM instruction. -/
structure ModCtx (c : Ctx) (pfx : Prefixes) (rexW : Bool) (reg : RegField) (rm : RmEnc) : Prop where
  pfx : c.pfx = { pfx with seg := rm.seg }
  w : c.w = rexW
  r : c.r = if 8 ≤ reg.num then 8 else 0
  rmc : RmCtx c rm
  needs : reg.needsRex = true → c.hasRex = true
  high : reg.highByte = true → c.hasRex = false

theorem modCtx_of {pfx rexW reg rm rex}
    (h : rexOf rexW (8 ≤ reg.num) rm.rexX rm.rexB (reg.needsRex || rm.needsRex)
      (reg.highByte || rm.highByte) = .ok rex) :
    ModCtx ⟨{ pfx with seg := rm.seg }, rex⟩ pfx rexW reg rm := by
  obtain ⟨hw, hr, hx, hb, hn, hh, -⟩ := rexOf_ok h
  refine ⟨rfl, hw, ?_, ⟨?_, ?_, rfl, ?_, ?_⟩, ?_, ?_⟩
  · simp only [Ctx.r, hr, decide_eq_true_eq]
  · simp only [Ctx.b, hb]
  · simp only [Ctx.x, hx]
  · intro h; exact hn (by simp [h])
  · intro h; exact hh (by simp [h])
  · intro h; exact hn (by simp [h])
  · intro h; exact hh (by simp [h])

theorem RmEnc.sib_length (r : RmEnc) {a : Arg Value} (hr : RmOK a r) :
    (r.sib.map Sib.byte).toList.length ≤ 1 := by
  cases r.sib <;> simp

/-- The inverse for an instruction encoded by `withModRM`, from the decoding of its opcode
onwards. -/
theorem inv_modrm {n : NormInstr Value} {wide : Bool} {pfx : Prefixes} {rexW : Bool}
    {opcode : List UInt8} {o : UInt8} {ops : List UInt8} {reg : RegField} {rmArg : Arg Value}
    {rm : RmEnc} {imm : Field} {e : Encoding}
    (he : withModRM pfx rexW opcode reg rm imm = .ok e) (hrm : RmOK rmArg rm)
    (hop : opcode = o :: ops) (hcs : pfx.cs = false) (h66 : pfx.extra66 = 0)
    (ho : isPfx o.toNat = false) (hrx : ¬(0x40 ≤ o.toNat ∧ o.toNat < 0x50))
    (hmem : ∀ m, Arg.mem m ∈ n.args → rmArg = .mem m) (hwide : wide = false)
    (himm : ∀ v, Arg.imm v ∈ n.args → v.isSym → SymIn v imm ∧ ImmWide (immKind n.mnem n.size) imm)
    (hseg0 : pfx.seg = none)
    (hsize : (if rm.seg.isSome then 1 else 0) + pfx.bytes.length + opcode.length + imm.size ≤ 8)
    (hdec : ∀ c, ModCtx c pfx rexW reg rm → ∀ dx ix, rm.disp.Holds dx → imm.Holds ix → ∀ N,
      (decode1 c N).run (o :: (ops ++ ModRM.byte ⟨rm.md, reg.num % 8, rm.rm⟩ ::
          (rm.tail dx ++ leBytes imm.size ix))) =
        .ok (n.fill (dispVal rm.disp dx) (immVal (immKind n.mnem n.size) imm ix), [])) :
    Inverse wide n e := by
  obtain ⟨rex, hrex, rfl⟩ := withModRM_ok he
  have hctx := modCtx_of (pfx := pfx) hrex
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · apply decodes_of o ops hop (by simpa using hcs) (by simpa using h66) ho hrx
    intro dx ix hd hi N
    simp only [gotFix_holds] at hd
    have := hdec _ hctx dx ix hd hi N
    simp only [gotFix_size, gotFix_dispVal, Encoding.ctx, RmEnc.tail, Option.map_some,
      Option.toList_some] at this ⊢
    simpa [List.append_assoc] using this
  · intro m hm hsym
    have := hrm.disp m (hmem m hm) hsym
    simp only [hwide, Bool.false_eq_true, ite_false, gotFix_size]
    exact ⟨gotFix_symIn this.1, this.2⟩
  · exact himm
  · have h1 := hrm.dsize
    have h2 := RmEnc.sib_length rm hrm
    have h3 : (rex.map Rex.byte).toList.length ≤ 1 := by cases rex <;> simp
    simp only [Encoding.size, Encoding.head, List.length_append, gotFix_size, Option.map_some,
      Option.toList_some, List.length_singleton] at h2 h3 ⊢
    have hp : ({ pfx with seg := rm.seg } : Prefixes).bytes.length =
        pfx.bytes.length + (if rm.seg.isSome then 1 else 0) := by
      rw [Prefixes.bytes_length, Prefixes.bytes_length, hseg0]
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      omega
    omega

end LeanX86Asm.Decode
