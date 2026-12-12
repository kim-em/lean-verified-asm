/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm.Decode.Inverse.Imm

/-!
# The inverse theorem: shared lemmas for the instruction forms

The `done` checks for a ModRM instruction, the prefix length bound, and the frames for
instructions without a ModRM byte (`plain`) and with the register in the opcode (`withOpReg`).
-/

namespace LeanX86Asm.Decode

open LeanX86Asm.Encode

/-- Inverting a bind, in either its `>>=` or its unfolded `match` form. -/
theorem bind_ok' {ε α β} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : Except.bind x f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

@[simp] theorem Field.size_none : Field.none.size = 0 := rfl

theorem Checked.nt_false {n : NormInstr Value} (hc : Checked n) (h1 : n.mnem ≠ .jmp)
    (h2 : n.mnem ≠ .call) : n.notrack = false := by
  have := hc.notrack
  simp only [NormInstr.notrackOk] at this
  cases hn : n.notrack
  · rfl
  · cases hm : n.mnem <;> simp_all

theorem Checked.rep_false {n : NormInstr Value} (hc : Checked n) (h1 : n.mnem ≠ .movs)
    (h2 : n.mnem ≠ .stos) : n.rep = false := by
  cases hr : n.rep
  · rfl
  · rcases hc.rep hr with h | h <;> contradiction

theorem Arg.seg?_isSome {a : Arg Value} (h : a.seg?.isSome = true) : a.isMem = true := by
  cases a <;> simp_all [Arg.seg?, Arg.isMem]

theorem done_modrm {n : NormInstr Value} {c : Ctx} {pfx : Prefixes} {rexW : Bool} {reg : RegField}
    {rm : RmEnc} {a : Arg Value} {u : Uses} (hc : Checked n) (hctx : ModCtx c pfx rexW reg rm)
    (hrm : RmOK a rm) (ha : a ∈ n.args) (haddr : pfx.addr32 = decide (n.addr = .W32))
    (hlock : pfx.lock = n.lock) (hnt : pfx.notrack = n.notrack) (hcs : pfx.cs = false)
    (h66 : pfx.extra66 = 0) (h1 : pfx.opsize = true → u.opsize = true)
    (h2 : pfx.rep.isSome = true → u.rep = true) (h3 : rexW = true → u.w = true)
    (dv iv : Value → Int) (args : List (Arg Int)) (hargs : args = n.args.map (Arg.fill dv iv))
    (s : List UInt8) :
    (done c u n.mnem n.size args n.rep).run s = .ok (n.fill dv iv, s) := by
  have hp := hctx.pfx
  apply done_fill n hc c u dv iv args hargs
  · rw [hp]; exact haddr
  · rw [hp]; exact hlock
  · rw [hp]; exact hnt
  · rw [hp]; exact hcs
  · rw [hp]; exact h66
  · intro hs
    rw [hctx.rmc.seg, hrm.seg] at hs
    have := Arg.seg?_isSome hs
    simp only [NormInstr.hasMem, List.any_eq_true]
    exact ⟨a, ha, by cases a <;> simp_all [Arg.isMem]⟩
  · rw [hp]; exact h1
  · rw [hp]; exact h2
  · rw [hctx.w]; exact h3

theorem Prefixes.len_basic (a o l nt : Bool) :
    ({ addr32 := a, opsize := o, lock := l, notrack := nt } : Prefixes).bytes.length ≤ 4 := by
  cases a <;> cases o <;> cases l <;> cases nt <;> decide

theorem ctx_size (c : Ctx) (w : Width) (h1 : c.pfx.opsize = (sizeBits w).1)
    (h2 : c.w = (sizeBits w).2) : c.size (decide (w = Width.W8)) = w := by
  cases w <;> simp_all [Ctx.size, sizeBits]

/-- The inverse for an instruction encoded by `plain`, from the decoding of its opcode
onwards. -/
theorem inv_plain {n : NormInstr Value} {wide : Bool} {pfx : Prefixes} {rexW : Bool}
    {opcode : List UInt8} {o : UInt8} {ops : List UInt8} {imm : Field}
    (hop : opcode = o :: ops) (hcs : pfx.cs = false) (h66 : pfx.extra66 = 0)
    (ho : isPfx o.toNat = false) (hrx : ¬(0x40 ≤ o.toNat ∧ o.toNat < 0x50))
    (hmem : ∀ m, Arg.mem m ∉ n.args)
    (himm : ∀ v, Arg.imm v ∈ n.args → v.isSym → SymIn v imm ∧ ImmWide (immKind n.mnem n.size) imm)
    (hsize : pfx.bytes.length + opcode.length + imm.size ≤ 14)
    (hdec : ∀ c : Ctx, c.pfx = pfx → c.rex = (if rexW then some { w := true } else none) →
      ∀ dx ix, imm.Holds ix → ∀ N,
      (decode1 c N).run (o :: (ops ++ leBytes imm.size ix)) =
        .ok (n.fill (dispVal .none dx) (immVal (immKind n.mnem n.size) imm ix), [])) :
    Inverse wide n (plain pfx rexW opcode imm) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · apply decodes_of o ops hop hcs h66 ho hrx
    intro dx ix _ hi N
    have := hdec ⟨pfx, _⟩ rfl rfl dx ix hi N
    dsimp only [plain, Encoding.ctx]
    simp only [Option.map_none, Option.toList_none, List.append_nil, Field.size_none, leBytes_zero,
      List.nil_append]
    exact this
  · intro m hm; exact absurd hm (hmem m)
  · exact himm
  · have h3 : ((if rexW then some ({ w := true } : Rex) else none).map Rex.byte).toList.length ≤ 1 := by
      split <;> simp
    simp only [plain, Encoding.size, Encoding.head, List.length_append, Option.map_none,
      Option.toList_none, List.length_nil, Field.size_none] at h3 ⊢
    omega

/-- The decoding context of an instruction with the register in the opcode. -/
structure OpRegCtx (c : Ctx) (pfx : Prefixes) (rexW : Bool) (r : RegField) : Prop where
  pfx : c.pfx = pfx
  w : c.w = rexW
  b : c.b = if 8 ≤ r.num then 8 else 0
  needs : r.needsRex = true → c.hasRex = true
  high : r.highByte = true → c.hasRex = false

/-- The inverse for an instruction encoded by `withOpReg`, from the decoding of its opcode
onwards. -/
theorem inv_opreg {n : NormInstr Value} {wide : Bool} {pfx : Prefixes} {rexW : Bool}
    {opcode : List UInt8} {last : UInt8} {r : RegField} {imm : Field} {e : Encoding}
    (he : withOpReg pfx rexW opcode last r imm = .ok e) (o : UInt8) (ops : List UInt8)
    (hop : opcode ++ [last + UInt8.ofNat (r.num % 8)] = o :: ops) (hcs : pfx.cs = false)
    (h66 : pfx.extra66 = 0) (ho : isPfx o.toNat = false) (hrx : ¬(0x40 ≤ o.toNat ∧ o.toNat < 0x50))
    (hmem : ∀ m, Arg.mem m ∉ n.args)
    (himm : ∀ v, Arg.imm v ∈ n.args → v.isSym → SymIn v imm ∧ ImmWide (immKind n.mnem n.size) imm)
    (hsize : pfx.bytes.length + opcode.length + imm.size ≤ 12)
    (hdec : ∀ c, OpRegCtx c pfx rexW r → ∀ dx ix, imm.Holds ix → ∀ N,
      (decode1 c N).run (o :: (ops ++ leBytes imm.size ix)) =
        .ok (n.fill (dispVal .none dx) (immVal (immKind n.mnem n.size) imm ix), [])) :
    Inverse wide n e := by
  obtain ⟨rex, hrex, rfl⟩ := withOpReg_ok he
  obtain ⟨hw, -, hx, hb, hn, hh, -⟩ := rexOf_ok hrex
  have hctx : OpRegCtx ⟨pfx, rex⟩ pfx rexW r := by
    refine ⟨rfl, hw, ?_, ?_, ?_⟩
    · simp only [Ctx.b, hb, decide_eq_true_eq]
    · intro h; exact hn (by simp [h])
    · intro h; exact hh (by simp [h])
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · apply decodes_of o ops hop hcs h66 ho hrx
    intro dx ix _ hi N
    have := hdec _ hctx dx ix hi N
    dsimp only [Encoding.ctx]
    simp only [Option.map_none, Option.toList_none, List.append_nil, Field.size_none, leBytes_zero,
      List.nil_append]
    exact this
  · intro m hm; exact absurd hm (hmem m)
  · exact himm
  · have h3 : (rex.map Rex.byte).toList.length ≤ 1 := by cases rex <;> simp
    simp only [Encoding.size, Encoding.head, List.length_append, Option.map_none,
      Option.toList_none, List.length_nil, Field.size_none, List.length_singleton] at h3 ⊢
    omega

end LeanX86Asm.Decode

namespace LeanX86Asm.Decode

open LeanX86Asm.Encode

theorem Prefixes.len_std (a o l : Bool) :
    ({ addr32 := a, opsize := o, lock := l } : Prefixes).bytes.length =
      (if a then 1 else 0) + (if o then 1 else 0) + (if l then 1 else 0) := by
  cases a <;> cases o <;> cases l <;> rfl

theorem seg_len_le (s : Option Segment) : (if s.isSome = true then 1 else 0) ≤ 1 := by
  split <;> omega

theorem isAcc_eq {r : RegW} {w : Width} (h : isAcc r = true) (hw : r.w = w) :
    r = ⟨w, .low .rax w⟩ := by
  obtain ⟨rw, reg⟩ := r
  simp only at hw; subst hw
  cases reg <;> simp_all [isAcc]
  rename_i x; cases x <;> simp_all

theorem ofDigit_digit (op : AluOp) : AluOp.ofDigit (op.digit % 8) = op := by cases op <;> rfl

theorem ImmOK.read0 {K v f rd} (hf : ImmOK K v f rd) (ix : Int) (hi : f.Holds ix) :
    rd.run (leBytes f.size ix) = .ok (immVal K f ix v, []) := by
  have := hf.read ix hi []
  rwa [List.append_nil] at this

set_option hygiene false in
/-- Reads the ModRM byte and then the operands of a ModRM instruction, in the `hdec` goal of
`inv_modrm` after the opcode's `decode1` lemma: the r/m operand (with `hrm : RmOK a r`,
`hshape`, `hctx : ModCtx ..`, `hd : r.disp.Holds dx`), an immediate (`hf : ImmOK ..`,
`hi : f.Holds ix`), and the ModRM `reg` register (`hsw : s.w = w`, or `hxn : n < 16` for an xmm
register). -/
macro "mr_tac" : tactic => `(tactic| (
  rw [StateT.run_bind, ModRM.read_byte _ _ _ hrm.md (Nat.mod_lt _ (by decide)) hrm.rm,
    except_bind_ok]
  dsimp only
  repeat (first
    | (rw [StateT.run_bind, rmGpr_read hrm hshape hctx.rmc _ dx hd _ _ rfl, except_bind_ok];
       dsimp only)
    | (rw [StateT.run_bind, rmXmm_read hrm hshape hctx.rmc _ dx hd _ _ rfl, except_bind_ok];
       dsimp only)
    | (rw [StateT.run_bind, rmMem_read hrm hctx.rmc _ dx hd _ _ rfl, except_bind_ok]; dsimp only)
    | (rw [StateT.run_bind, hf.read0 ix hi, except_bind_ok]; dsimp only)
    | (rw [regGpr_ofReg c _ hsw _ _ hctx.r hctx.needs hctx.high])
    | (rw [regXmm_num c _ hxn _ _ hctx.r]))))

end LeanX86Asm.Decode
