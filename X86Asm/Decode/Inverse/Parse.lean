/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Decode.Inverse.Resolve

/-!
# The inverse theorem: reading back the parts of an instruction

Each part of the instruction format (SDM Vol. 2A, chapter 2) is read back by the decoder as the
encoder wrote it: legacy prefixes (`parsePrefixes_bytes`), the REX prefix (`decodeCore_split`),
the ModRM byte (`ModRM.read_byte`), an r/m operand with its SIB byte and displacement
(`rmGpr_enc`, `rmXmm_enc`, `rmMem_enc`), the `reg` field (`regGpr_ofReg`), immediates of each
width (`leInt_run`, `leU_run`, `immZ_run`), and the final prefix checks (`done_ok`).
-/

@[expose] public section

namespace X86Asm.Decode

open X86Asm.Encode

/-! ## Bytes and immediates -/

theorem leInt_run (n : Nat) (v : Int) (rest : List UInt8) :
    (leInt n).run (leBytes n v ++ rest) = .ok (signed (8 * n) v, rest) := by
  simp only [leInt, StateT.run_bind, leNat_leBytes, except_bind_ok]
  show Except.ok _ = _
  have hpos : (0 : Int) < 2 ^ (8 * n) := Int.pow_pos (by decide)
  have h0 := Int.emod_nonneg v (Int.ne_of_gt hpos)
  rw [Int.toNat_of_nonneg h0]
  unfold signed
  have e : ((2 ^ (8 * n) : Nat) : Int) = 2 ^ (8 * n) := by norm_cast
  rw [← e, Int.emod_bmod]

theorem leU_run (n : Nat) (v : Int) (rest : List UInt8) :
    (leU n).run (leBytes n v ++ rest) = .ok (v % 2 ^ (8 * n), rest) := by
  simp only [leU, StateT.run_bind, leNat_leBytes, except_bind_ok]
  show Except.ok _ = _
  have hpos : (0 : Int) < 2 ^ (8 * n) := Int.pow_pos (by decide)
  have h0 := Int.emod_nonneg v (Int.ne_of_gt hpos)
  rw [Int.toNat_of_nonneg h0]

/-- The width in bytes of an operand-size immediate (`iz`). -/
def immBytes : Width → Nat
  | .W8 => 1
  | .W16 => 2
  | _ => 4

theorem immZ_run (w : Width) (v : Int) (rest : List UInt8) :
    (Decode.immZ w).run (leBytes (immBytes w) v ++ rest) = .ok (signed (8 * immBytes w) v, rest) := by
  cases w <;> exact leInt_run _ _ _

/-! ## Prefixes -/

/-- The bytes `parsePrefixes` consumes. -/
def isPfx (n : Nat) : Bool :=
  n == 0x64 || n == 0x65 || n == 0x67 || n == 0x66 || n == 0xF0 || n == 0xF2 || n == 0xF3 ||
    n == 0x26 || n == 0x2E || n == 0x36 || n == 0x3E

/-- A list of bytes that doesn't start with a prefix. -/
def NoPfx (l : List UInt8) : Prop := ∀ b ∈ l.head?, isPfx b.toNat = false

theorem parsePrefixes_stop (p : Prefixes) (rest : List UInt8) (h : NoPfx rest) :
    parsePrefixes p rest = .ok (p, rest) := by
  cases rest with
  | nil => rfl
  | cons b rest =>
    have hb := h b rfl
    simp only [isPfx, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hb
    unfold parsePrefixes
    split <;> simp_all

theorem parsePrefixes_bytes (p : Prefixes) (hcs : p.cs = false) (h66 : p.extra66 = 0)
    (rest : List UInt8) (h : NoPfx rest) :
    parsePrefixes {} (p.bytes ++ rest) = .ok (p, rest) := by
  obtain ⟨seg, addr32, opsize, lock, rep, cs, extra66, notrack⟩ := p
  simp only at hcs h66
  subst hcs h66
  have hs := fun p => parsePrefixes_stop p rest h
  cases seg with
  | none => cases addr32 <;> cases opsize <;> cases lock <;> cases notrack <;>
      rcases rep with _ | ⟨_ | _⟩ <;> simp [Prefixes.bytes, parsePrefixes, hs, Segment.byte, RepPfx.byte]
  | some sg => cases sg <;> cases addr32 <;> cases opsize <;> cases lock <;> cases notrack <;>
      rcases rep with _ | ⟨_ | _⟩ <;> simp [Prefixes.bytes, parsePrefixes, hs, Segment.byte, RepPfx.byte]

/-! ## REX and the start of decoding -/

theorem Rex.byte_toNat (x : Rex) : (Rex.byte x).toNat =
    64 + (if x.w then 8 else 0) + (if x.r then 4 else 0) + (if x.x then 2 else 0) +
      (if x.b then 1 else 0) := by
  obtain ⟨w, r, xx, b⟩ := x
  cases w <;> cases r <;> cases xx <;> cases b <;> rfl

/-- `decodeCore` reads the prefixes and the REX prefix, then decodes from the opcode. -/
theorem decodeCore_split (p : Prefixes) (rex : Option Rex) (o : UInt8) (tail : List UInt8)
    (hcs : p.cs = false) (h66 : p.extra66 = 0) (ho : isPfx o.toNat = false)
    (hr : ¬(0x40 ≤ o.toNat ∧ o.toNat < 0x50)) :
    decodeCore (p.bytes ++ (rex.map Rex.byte).toList ++ o :: tail) =
      (fun a => (a.1, (p.bytes ++ (rex.map Rex.byte).toList ++ o :: tail).length - a.2.length)) <$>
        (decode1 { pfx := p, rex } (p.bytes ++ (rex.map Rex.byte).toList ++ o :: tail).length).run
          (o :: tail) := by
  generalize hN : (p.bytes ++ (rex.map Rex.byte).toList ++ o :: tail).length = N
  have hrest : NoPfx ((rex.map Rex.byte).toList ++ o :: tail) := by
    intro b hb
    cases rex with
    | none => simp at hb; subst hb; exact ho
    | some x =>
      simp at hb; subst hb
      rw [Rex.byte_toNat]; obtain ⟨w, r, xx, b⟩ := x
      cases w <;> cases r <;> cases xx <;> cases b <;> rfl
  unfold decodeCore
  rw [List.append_assoc, parsePrefixes_bytes p hcs h66 _ hrest, ← List.append_assoc, hN]
  simp only [except_bind_ok]
  cases rex with
  | none =>
    simp only [Option.map_none, Option.toList_none, List.nil_append, hr, ite_false]
    rfl
  | some x =>
    simp only [Option.map_some, Option.toList_some, List.cons_append, List.nil_append]
    have hx : (0x40 ≤ (Rex.byte x).toNat ∧ (Rex.byte x).toNat < 0x50) := by
      rw [Rex.byte_toNat]; split <;> split <;> split <;> split <;> omega
    rw [if_pos hx]
    have : Rex.mk (decide ((Rex.byte x).toNat / 8 % 2 = 1)) (decide ((Rex.byte x).toNat / 4 % 2 = 1))
        (decide ((Rex.byte x).toNat / 2 % 2 = 1)) (decide ((Rex.byte x).toNat % 2 = 1)) = x := by
      rw [Rex.byte_toNat]; obtain ⟨w, r, xx, b⟩ := x
      cases w <;> cases r <;> cases xx <;> cases b <;> rfl
    rw [this]
    rfl

/-! ## ModRM and SIB -/

theorem ModRM.read_byte (md reg rm : Nat) (h1 : md < 4) (h2 : reg < 8) (h3 : rm < 8)
    (rest : List UInt8) :
    ModRM.read.run (ModRM.byte ⟨md, reg, rm⟩ :: rest) = .ok (⟨md, reg, rm⟩, rest) := by
  have e : (ModRM.byte ⟨md, reg, rm⟩).toNat = md * 64 + reg * 8 + rm := by
    simp only [ModRM.byte]
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
  simp only [ModRM.read, StateT.run_bind, byte_run, except_bind_ok]
  show Except.ok _ = _
  rw [e]
  first | done | (congr 3 <;> omega)

theorem Sib.byte_toNat (s : Sib) (h1 : s.scale < 4) (h2 : s.index < 8) (h3 : s.base < 8) :
    (Sib.byte s).toNat = s.scale * 64 + s.index * 8 + s.base := by
  obtain ⟨sc, i, b⟩ := s
  simp only at h1 h2 h3
  simp only [Sib.byte]
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]

/-! ## Registers -/

theorem Reg64.ofNum_split (r : Reg64) : Reg64.ofNum (r.num % 8 + if 8 ≤ r.num then 8 else 0) = r := by
  cases r <;> rfl

theorem Reg64.num_ne_four (r : Reg64) (h : r ≠ .rsp) : r.num ≠ 4 := by
  cases r <;> simp_all [Reg64.num]

theorem scaleOf_scaleBits (w : Width) : scaleOf w.scaleBits = w := by cases w <;> rfl

theorem Width.scaleBits_lt (w : Width) : w.scaleBits < 4 := by cases w <;> decide

/-- A register is decoded from its number, given that the REX prefix is present when it needs
one and absent for `%ah`..`%bh`. -/
theorem regOfNum_info (r : RegW) (rex : Bool) (h1 : (regInfo r.reg).needsRex → rex)
    (h2 : (regInfo r.reg).highByte → rex = false) :
    regOfNum r.w (regInfo r.reg).num rex = r := by
  obtain ⟨w, reg⟩ := r
  cases reg with
  | low r w =>
    cases r <;> cases w <;> cases rex <;> simp_all (config := {decide := true}) [regInfo, regOfNum, Reg64.num] <;> rfl
  | ah => simp_all [regInfo, regOfNum]
  | bh => simp_all [regInfo, regOfNum]
  | ch => simp_all [regInfo, regOfNum]
  | dh => simp_all [regInfo, regOfNum]

theorem regInfo_num_lt {w} (r : Reg w) : (regInfo r).num < 16 := by
  cases r with
  | low r w => cases r <;> simp [regInfo, Reg64.num]
  | _ => decide

theorem num_split (n : Nat) (h : n < 16) : n % 8 + (if 8 ≤ n then 8 else 0) = n := by
  split <;> omega

end X86Asm.Decode
