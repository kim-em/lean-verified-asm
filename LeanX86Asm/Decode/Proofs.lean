/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import LeanX86Asm.Decode.Normalise

/-!
# `decode` inverts `encode`, for some instruction families

`Inverts bs n` says that the encoder accepts the resolved normalised instruction `n` and that
decoding its bytes gives back `n` and the encoding's length. It is proved here for

* the branches to a constant displacement (`jcc`, `jmp`, `call`), in both branch forms, for
  every displacement in range;
* the instructions without operands (`ret`, `leave`, `ud2`, `hlt`, `endbr64`, `mfence`, `cld`,
  `std`, and `nop` of every length the encoder accepts, 1 to 11 bytes), at the default 64-bit size
  (`inverts_nullary`), and the 16-bit `leave` (`inverts_leave`);
* `push`/`pop` of every register, at both operand sizes.

The byte-level lemmas (`leNat_leBytes`, `leInt_leBytes`) are the ones every family with an
immediate or a displacement needs.

**What is not proved.** These lemmas start at `encodeNorm` on a resolved instruction and need an
encoding without fixups. The public contract stated in `LeanX86Asm.Decode.Normalise` (for every
Kraken instruction `i` that `encode` accepts, `decodeList` of `f.resolve L pc` is
`normalise L pc i` with length `f.size`) goes through `lower` and symbol resolution and covers
every family; that full resolved inverse is outstanding, tracked for milestone 8. Until then it
is checked only on generated instances, by the round-trip test and against GNU `as` by the
oracle.
-/

namespace LeanX86Asm.Decode

open LeanX86Asm.Encode

/-! ## Monad and byte lemmas -/

@[simp] theorem except_bind_ok {ε α β} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

@[simp] theorem except_bind_error {ε α β} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = .error e := rfl

@[simp] theorem except_map_ok {ε α β} (a : α) (f : α → β) :
    (f <$> (Except.ok a : Except ε α)) = .ok (f a) := rfl

@[simp] theorem byte_run (b : UInt8) (rest : List UInt8) :
    byte.run (b :: rest) = .ok (b.toNat, rest) := rfl

/-- Reading `n` bytes little-endian inverts writing them. -/
theorem leNat_run (n x : Nat) (rest : List UInt8) :
    (leNat n).run (leBytesNat n x ++ rest) = .ok (x % 256 ^ n, rest) := by
  induction n generalizing x with
  | zero => simp [leNat, leBytesNat, Nat.mod_one]; rfl
  | succ n ih =>
    simp only [leNat, leBytesNat, List.cons_append, StateT.run_bind, byte_run]
    simp only [bind, Except.bind, ih]
    show Except.ok _ = _
    congr 2
    rw [UInt8.toNat_ofNat', show 256 ^ (n + 1) = 256 * 256 ^ n by rw [Nat.pow_succ, Nat.mul_comm],
      Nat.mod_mul]

theorem leNat_leBytes (n : Nat) (v : Int) (rest : List UInt8) :
    (leNat n).run (leBytes n v ++ rest) = .ok ((v % 2 ^ (8 * n)).toNat, rest) := by
  rw [leBytes, leNat_run]
  congr
  apply Nat.mod_eq_of_lt
  have e : (2 : Int) ^ (8 * n) = ((2 ^ (8 * n) : Nat) : Int) := by norm_cast
  have h : (0 : Int) < ((2 ^ (8 * n) : Nat) : Int) := by have := Nat.two_pow_pos (8 * n); omega
  have := Int.emod_lt_of_pos v h
  have h0 := Int.emod_nonneg v (Int.ne_of_gt h)
  rw [show (256 : Nat) ^ n = 2 ^ (8 * n) by rw [Nat.pow_mul], e]
  omega

theorem leBytesNat_length (n x : Nat) : (leBytesNat n x).length = n := by
  induction n generalizing x <;> simp [leBytesNat, *]

@[simp] theorem leBytes_length (n : Nat) (v : Int) : (leBytes n v).length = n :=
  leBytesNat_length ..

/-- Reading a signed `n`-byte field inverts writing a value in its range. -/
theorem leInt_leBytes (n : Nat) (v : Int) (hle : -(2 ^ (8 * n) : Int) ≤ v * 2)
    (hlt : v * 2 < 2 ^ (8 * n)) : (leInt n).run (leBytes n v) = .ok (v, []) := by
  have e : (2 : Int) ^ (8 * n) = ((2 ^ (8 * n) : Nat) : Int) := by norm_cast
  have hpos : (0 : Int) < ((2 ^ (8 * n) : Nat) : Int) := by have := Nat.two_pow_pos (8 * n); omega
  have h0 := Int.emod_nonneg v (Int.ne_of_gt hpos)
  have h := leNat_leBytes n v []
  simp only [List.append_nil] at h
  simp only [leInt, StateT.run_bind, h, except_bind_ok]
  show Except.ok _ = _
  rw [e] at hle hlt ⊢
  rw [Int.toNat_of_nonneg h0, signed, Int.emod_bmod, Int.bmod_eq_of_le_mul_two] <;> omega

/-! ## The statement -/

/-- A resolved normalised instruction as encoder input. -/
def NormInstr.lift (n : NormInstr Int) : NormInstr Value :=
  { n with args := n.args.map (Arg.map .const) }

/-- The encoder accepts `n`, and decoding its bytes gives `n` back with the encoding's length. -/
def Inverts (bs : BranchSize) (n : NormInstr Int) : Prop :=
  ∃ e, encodeNorm bs (NormInstr.lift n) = .ok e ∧
    e.serialize.fixups = [] ∧ decodeList e.serialize.bytes = .ok (n, e.size)

/-! ## Branches -/

/-- The displacement width of a branch form, in bytes. -/
def _root_.LeanX86Asm.Encode.BranchSize.bytes : BranchSize → Nat
  | .short => 1
  | .near => 4

def jccOpcode : BranchSize → CondCode → List UInt8
  | .short, cc => [0x70 + UInt8.ofNat cc.num]
  | .near, cc => [0x0F, 0x80 + UInt8.ofNat cc.num]

def jmpOpcode : BranchSize → List UInt8
  | .short => [0xEB]
  | .near => [0xE9]

/-- The encoding of a branch with displacement `v`: `opcode` and a `bs.bytes`-byte field. -/
def relEnc (bs : BranchSize) (opcode : List UInt8) (v : Int) : Encoding :=
  { opcode, imm := .const bs.bytes v }

theorem relField_ok (bs : BranchSize) (v : Int) (hle : -(2 ^ (8 * bs.bytes) : Int) ≤ v * 2)
    (hlt : v * 2 < 2 ^ (8 * bs.bytes)) :
    relField bs.bytes (.const v) = .ok (.const bs.bytes v) := by
  cases bs <;> simp only [BranchSize.bytes] at hle hlt ⊢ <;> simp only [relField] <;> split <;>
    first | rfl | (exfalso; simp_all; omega)

/-- What the branch proofs unfold. -/
macro "branch_simp" h:ident hr:ident : tactic => `(tactic|
  simp [encodeNorm, encodeChecks, encodeBody, NormInstr.lift, Arg.map, $hr:ident, plain, Mnem.sizeless, NormInstr.hasMem,
    Mnem.usesAddrSize, Arg.isMem, NormInstr.notrackOk, relEnc, BranchSize.bytes, CondCode.num, jccOpcode, jmpOpcode,
    Encoding.serialize, Encoding.head, Prefixes.bytes, Field.bytes, Field.fixups, Field.size,
    Encoding.size, decodeList, decodeCore, List.take_of_length_le, leBytes_length, parsePrefixes,
    decode1, decode0F, $h:ident, done, Ctx.w, Ctx.aw,
    CondCode.ofNum])

theorem _root_.CondCode.num_lt (cc : CondCode) : cc.num < 16 := by cases cc <;> decide
theorem _root_.CondCode.ofNum_num (cc : CondCode) : CondCode.ofNum cc.num = cc := by
  cases cc <;> rfl
theorem ite_of_not {α} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : ite c a b = b := by simp [h]
theorem ite_of {α} {c : Prop} [Decidable c] {a b : α} (h : c) : ite c a b = a := by simp [h]

theorem parsePrefixes_other (p : Prefixes) (b : UInt8) (rest : List UInt8)
    (h : b.toNat ∉ [0x64, 0x65, 0x67, 0x66, 0xF0, 0xF2, 0xF3, 0x26, 0x2E, 0x36, 0x3E]) :
    parsePrefixes p (b :: rest) = .ok (p, b :: rest) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  unfold parsePrefixes
  split <;> simp_all

/-- The one-byte opcodes `70+cc` decode as `jcc cc rel8`. -/
theorem decode1_jcc8 (c : Ctx) (total n : Nat) (hn : n < 16) (tail : List UInt8) :
    (decode1 c total).run (UInt8.ofNat (112 + n) :: tail) =
      (do let v ← leInt 1; done c {} (.jcc (CondCode.ofNum n)) .W64 [.imm v]).run tail := by
  have e : (UInt8.ofNat (112 + n)).toNat = 112 + n := by rw [UInt8.toNat_ofNat']; omega
  simp only [decode1, StateT.run_bind, byte_run, e, except_bind_ok]
  rw [ite_of_not (by omega), ite_of_not (by omega), ite_of (by omega)]
  simp only [Nat.add_sub_cancel_left, StateT.run_bind]

/-- The two-byte opcodes `0F 80+cc` decode as `jcc cc rel32`. -/
theorem decode0F_jcc32 (c : Ctx) (total n : Nat) (hn : n < 16) (tail : List UInt8) :
    (decode0F c total).run (UInt8.ofNat (128 + n) :: tail) =
      (do let v ← leInt 4; done c {} (.jcc (CondCode.ofNum n)) .W64 [.imm v]).run tail := by
  have e : (UInt8.ofNat (128 + n)).toNat = 128 + n := by rw [UInt8.toNat_ofNat']; omega
  simp only [decode0F, StateT.run_bind, byte_run, e, except_bind_ok]
  rw [ite_of_not (by omega), ite_of (by omega)]
  simp only [Nat.add_sub_cancel_left, StateT.run_bind]

/-- On at most 15 bytes, `decodeList` is `decodeCore`. -/
theorem decodeList_eq (bs : List UInt8) (h : bs.length ≤ 15) : decodeList bs = decodeCore bs := by
  unfold decodeList
  rw [List.take_of_length_le h]
  split
  · rename_i heq
    rw [heq, if_neg (by omega)]
  · rfl

/-- Decoding an instruction without prefixes. -/
theorem decodeCore_noPrefix (b : UInt8) (tail : List UInt8)
    (hb : b.toNat ∉ [0x64, 0x65, 0x67, 0x66, 0xF0, 0xF2, 0xF3, 0x26, 0x2E, 0x36, 0x3E])
    (hr : ¬(0x40 ≤ b.toNat ∧ b.toNat < 0x50)) :
    decodeCore (b :: tail) = (fun a => (a.1, (tail.length + 1) - a.2.length)) <$>
      (decode1 { pfx := {}, rex := none } (tail.length + 1)).run (b :: tail) := by
  simp only [decodeCore, parsePrefixes_other _ _ _ hb, except_bind_ok, ite_of_not hr,
    List.length_cons]
  rfl

/-- Finishing an instruction with no prefixes and no memory operand. -/
theorem done_plain (mnem : Mnem) (args : List (Arg Int)) (h : ∀ a ∈ args, a.isMem = false) :
    (done { pfx := {}, rex := none } {} mnem .W64 args).run [] =
      .ok ({ mnem, args }, []) := by
  have : NormInstr.hasMem
      { mnem, size := .W64, addr := .W64, lock := false, rep := false, args } = false := by
    simp only [NormInstr.hasMem, List.any_eq_false]
    intro a ha; have := h a ha; cases a <;> simp_all [Arg.isMem]
  simp [done, Ctx.w, Ctx.aw, this]
  rfl

theorem inverts_jcc (bs : BranchSize) (cc : CondCode) (v : Int)
    (hle : -(2 ^ (8 * bs.bytes) : Int) ≤ v * 2) (hlt : v * 2 < 2 ^ (8 * bs.bytes)) :
    Inverts bs { mnem := .jcc cc, args := [.imm v] } := by
  have h := leInt_leBytes bs.bytes v hle hlt
  have hr := relField_ok bs v hle hlt
  have h16 := cc.num_lt
  have hd := done_plain (.jcc cc) [.imm v] (by simp [Arg.isMem])
  rw [← cc.ofNum_num] at hd
  refine ⟨relEnc bs (jccOpcode bs cc) v, ?_, ?_⟩ <;> cases bs <;>
    simp only [BranchSize.bytes] at h hr
  · simp [encodeNorm, encodeChecks, encodeBody, NormInstr.lift, Arg.map, hr, plain, Mnem.sizeless, NormInstr.hasMem,
      Mnem.usesAddrSize, Arg.isMem, NormInstr.notrackOk, relEnc, BranchSize.bytes, jccOpcode]
  · simp [encodeNorm, encodeChecks, encodeBody, NormInstr.lift, Arg.map, hr, plain, Mnem.sizeless, NormInstr.hasMem,
      Mnem.usesAddrSize, Arg.isMem, NormInstr.notrackOk, relEnc, BranchSize.bytes, jccOpcode]
  · have e : (0x70 : UInt8) + UInt8.ofNat cc.num = UInt8.ofNat (112 + cc.num) := by
      rw [UInt8.ofNat_add]; rfl
    have et : (UInt8.ofNat (112 + cc.num)).toNat = 112 + cc.num := by
      rw [UInt8.toNat_ofNat']; omega
    refine ⟨rfl, ?_⟩
    simp only [relEnc, BranchSize.bytes, jccOpcode, Encoding.serialize, Encoding.head,
      Prefixes.bytes, Field.bytes, Encoding.size, Field.size, e]
    simp only [Option.map_none, Option.toList_none, Bool.false_eq_true, ite_false, List.nil_append,
      List.cons_append, List.append_nil, List.replicate_zero]
    rw [decodeList_eq _ (by simp), decodeCore_noPrefix _ _ (by simp only [et]; simp; omega) (by omega),
      decode1_jcc8 _ _ _ h16, StateT.run_bind, h, except_bind_ok, hd]
    simp [CondCode.ofNum_num]
  · have e : (0x80 : UInt8) + UInt8.ofNat cc.num = UInt8.ofNat (128 + cc.num) := by
      rw [UInt8.ofNat_add]; rfl
    refine ⟨rfl, ?_⟩
    simp only [relEnc, BranchSize.bytes, jccOpcode, Encoding.serialize, Encoding.head,
      Prefixes.bytes, Field.bytes, Encoding.size, Field.size, e]
    simp only [Option.map_none, Option.toList_none, Bool.false_eq_true, ite_false, List.nil_append,
      List.cons_append, List.append_nil, List.replicate_zero]
    rw [decodeList_eq _ (by simp), decodeCore_noPrefix _ _ (by decide) (by decide)]
    have e15 : (15 : UInt8).toNat = 15 := rfl
    simp only [decode1, StateT.run_bind, byte_run, except_bind_ok, e15]
    rw [ite_of_not (by decide), ite_of_not (by decide), ite_of_not (by decide),
      ite_of_not (by decide), ite_of_not (by decide)]
    show _ = _
    rw [decode0F_jcc32 _ _ _ h16, StateT.run_bind, h, except_bind_ok, hd]
    simp [CondCode.ofNum_num]

set_option maxHeartbeats 1000000 in
theorem inverts_jmp (bs : BranchSize) (v : Int)
    (hle : -(2 ^ (8 * bs.bytes) : Int) ≤ v * 2) (hlt : v * 2 < 2 ^ (8 * bs.bytes)) :
    Inverts bs { mnem := .jmp, args := [.imm v] } := by
  have h := leInt_leBytes bs.bytes v hle hlt
  have hr := relField_ok bs v hle hlt
  refine ⟨relEnc bs (jmpOpcode bs) v, ?_, ?_⟩ <;>
    cases bs <;> simp only [BranchSize.bytes] at h hr <;> branch_simp h hr

set_option maxHeartbeats 1000000 in
/-- `call` is always near, whatever the branch form. -/
theorem inverts_call (bs : BranchSize) (v : Int)
    (hle : -(2 ^ 32 : Int) ≤ v * 2) (hlt : v * 2 < 2 ^ 32) :
    Inverts bs { mnem := .call, args := [.imm v] } := by
  have h := leInt_leBytes 4 v hle hlt
  have hr := relField_ok .near v hle hlt
  simp only [BranchSize.bytes] at hr
  refine ⟨relEnc .near [0xE8] v, ?_, ?_⟩ <;> branch_simp h hr

/-! ## Instructions without operands, and `push`/`pop` of a register

These are finite families, so each instance is checked by evaluation (`rfl`). -/

/-- The instructions without operands, at the default operand size `W64` (for `leave`, the
64-bit form `C9`; `inverts_leave` covers `66 C9`). -/
theorem inverts_nullary (bs : BranchSize) (m : Mnem)
    (hm : m ∈ [.ret, .leave, .ud2, .hlt, .endbr64, .mfence, .cld, .std, .nop 1, .nop 2, .nop 3,
      .nop 4, .nop 5, .nop 6, .nop 7, .nop 8, .nop 9, .nop 10, .nop 11]) :
    Inverts bs { mnem := m } := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> cases bs <;> exact ⟨_, rfl, rfl, rfl⟩

/-- `leave` at both operand sizes it has in 64-bit mode (`C9`, `66 C9`). -/
theorem inverts_leave (bs : BranchSize) (w : Width) (hw : w = .W64 ∨ w = .W16) :
    Inverts bs { mnem := .leave, size := w } := by
  rcases hw with rfl | rfl <;> cases bs <;> exact ⟨_, rfl, rfl, rfl⟩

theorem inverts_push_pop (bs : BranchSize) (push : Bool) (w : Width) (hw : w = .W64 ∨ w = .W16)
    (r : Reg64) :
    Inverts bs
      { mnem := if push then .push else .pop, size := w, args := [.reg ⟨w, .low r w⟩] } := by
  rcases hw with rfl | rfl <;> cases push <;> cases bs <;> cases r <;> exact ⟨_, rfl, rfl, rfl⟩

end LeanX86Asm.Decode
