/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import LeanX86Asm.Decode.Proofs

/-!
# The inverse theorem: fields and resolution

The full encode–resolve–decode inverse is proved in two halves, joined here:

* **decoding** (`Decodes`): for every encoding `e` that `encodeBody` produces from an `n` that
  passed `encodeChecks` (`Checked n`, a hypothesis of `encodeBody_inverse`: `encodeBody` alone
  does not check, e.g. it encodes a `.ret` of size `.W16` as `C3`, which decodes at size `.W64`),
  and any contents `dx` and `ix` of its relocated displacement and immediate fields (a constant
  field keeps its constant, the `Field.Holds` hypotheses), `decodeCore` of `e.head ++ leBytes e.disp.size dx ++ leBytes e.imm.size ix`
  is `n` with its displacement and immediate filled in from `dx` and `ix` (`NormInstr.fill`), and
  the encoding's length;
* **resolution** (`FieldsOK`): every symbolic value of `n` sits in a field of a relocation kind
  that measures it the way `Value.eval` does (PC-relative exactly when anchored, with the value's
  modifier), wide enough for the canonical value.

`resolve_decode` turns the two into the resolved statement: whenever
`e.serialize.resolve L pc R` succeeds, `NormInstr.resolve` of `n` (at `pc`, with end
`pc + e.size`) succeeds too and `decodeList` of the resolved bytes gives it back.
-/

namespace LeanX86Asm.Decode

open LeanX86Asm.Encode

/-! ## `Except` -/

theorem bind_eq_ok {ε α β} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem map_eq_ok {ε α β} {x : Except ε α} {f : α → β} {b : β} :
    (f <$> x) = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp [Functor.map, Except.map]

theorem pure_eq_ok {ε α} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

theorem mapM_ok {ε α β} (f : α → Except ε β) (g : α → β) :
    ∀ (l : List α), (∀ a ∈ l, f a = .ok (g a)) → l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (by simp), mapM_ok f g l (fun b hb => h b (by simp [hb]))]
    rfl

/-! ## Signed reductions -/

theorem signed_emod64 (b : Nat) (hb : b ≤ 64) (x : Int) : signed b (x % 2 ^ 64) = signed b x := by
  have hd : (2 : Int) ^ b ∣ 2 ^ 64 := ⟨2 ^ (64 - b), by rw [← Int.pow_add, Nat.add_sub_cancel' hb]⟩
  have e : ((2 ^ b : Nat) : Int) = 2 ^ b := by norm_cast
  unfold signed
  rw [← Int.emod_bmod (x % 2 ^ 64), ← Int.emod_bmod x, e, Int.emod_emod_of_dvd _ hd]

theorem signed_signed (b c : Nat) (hb : b ≤ c) (x : Int) : signed b (signed c x) = signed b x := by
  unfold signed
  exact Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow 2 hb)

theorem signed_of_range (b : Nat) (hb : 0 < b) (x : Int) (h1 : -2 ^ (b - 1) ≤ x)
    (h2 : x < 2 ^ (b - 1)) : signed b x = x := by
  unfold signed
  have e : ((2 ^ b : Nat) : Int) = 2 * 2 ^ (b - 1) := by
    rw [show b = (b - 1) + 1 by omega, Nat.pow_succ]; push_cast; rw [Int.mul_comm]
  rw [Int.bmod_eq_of_le_mul_two] <;> rw [e] <;> omega

end LeanX86Asm.Decode

namespace LeanX86Asm.Encode

open LeanX86Asm.Decode

/-! ## Filling in the fields -/

/-- The decoded value of a displacement `v` held in field `f`, with field contents `x`. -/
def dispVal (f : Field) (x : Int) : Value → Int
  | .const c => c
  | .sym .. => signed (8 * f.size) x

/-- The decoded value of an immediate `v` of kind `k` held in field `f`, with field contents
`x`. -/
def immVal (k : ImmKind) (f : Field) (x : Int) : Value → Int
  | .const c => k.canon c
  | .sym .. =>
    match k with
    | .u8 => x % 256
    | _ => signed (8 * f.size) x

def Arg.fill (dv iv : Value → Int) : Arg Value → Arg Int
  | .reg r => .reg r
  | .xmm n => .xmm n
  | .mem m => .mem (m.map dv)
  | .imm v => .imm (iv v)

/-- `n` with its displacements and immediates evaluated by `dv` and `iv`. -/
def NormInstr.fill (n : NormInstr Value) (dv iv : Value → Int) : NormInstr Int :=
  { mnem := n.mnem, size := n.size, addr := n.addr, lock := n.lock, rep := n.rep,
    notrack := n.notrack, args := n.args.map (Arg.fill dv iv) }

/-- A field holds `x`: a constant field holds its constant. -/
def Field.Holds (f : Field) (x : Int) : Prop := ∀ n c, f = .const n c → x = c

def Value.isSym : Value → Bool
  | .sym .. => true
  | .const _ => false

/-- What decoding needs: for every field contents, the decoder gives `n` back. -/
def Decodes (n : NormInstr Value) (e : Encoding) : Prop :=
  ∀ dx ix, e.disp.Holds dx → e.imm.Holds ix →
    decodeCore (e.head ++ leBytes e.disp.size dx ++ leBytes e.imm.size ix) =
      .ok (n.fill (dispVal e.disp dx) (immVal (immKind n.mnem n.size) e.imm ix), e.size)

/-- A symbolic value in a relocated field of a kind that measures it as `Value.eval` does. -/
def SymIn (v : Value) (f : Field) : Prop :=
  ∃ kind s k a, v = .sym s k a kind.modifier? ∧ f = .sym kind s k a ∧ kind.pcrel = a.isSome

/-- The field of an immediate is wide enough for its canonical value. -/
def ImmWide (k : ImmKind) : Field → Prop
  | .sym kind .. =>
    match k with
    | .opsize w =>
      8 * kind.bytes = w.bits ∨ (w = .W64 ∧ kind.bytes = 4 ∧ kind.range = some (-2 ^ 31, 2 ^ 31 - 1))
    | .u8 => kind.bytes = 1
    | .rel => (kind.bytes = 1 ∧ kind.range = some (-2 ^ 7, 2 ^ 7 - 1)) ∨
      (kind.bytes = 4 ∧ kind.range = some (-2 ^ 31, 2 ^ 31 - 1))
  | _ => True

/-- What resolution needs: every symbolic displacement and immediate is in a suitable field. -/
structure FieldsOK (wide : Bool) (n : NormInstr Value) (e : Encoding) : Prop where
  disp : ∀ m, Arg.mem m ∈ n.args → m.disp.isSym →
    SymIn m.disp e.disp ∧ e.disp.size = if wide then 8 else 4
  imm : ∀ v, Arg.imm v ∈ n.args → v.isSym → SymIn v e.imm ∧ ImmWide (immKind n.mnem n.size) e.imm

end LeanX86Asm.Encode

namespace LeanX86Asm.Decode

open LeanX86Asm.Encode

/-! ## Resolution of an encoding -/

/-- The value resolution puts in a field at byte `off` of an instruction of `len` bytes (0 for
an absent field, the constant for a constant one). -/
def _root_.LeanX86Asm.Encode.Field.res (L : Kraken.Label → Option Int) (R : SymModifier → Kraken.Label → Option Int)
    (pc : Int) (off len : Nat) : Field → Except ResolveError Int
  | .none => .ok 0
  | .const _ c => .ok c
  | f@(.sym ..) =>
    match f.fixups off len with
    | [x] => x.value L pc R
    | _ => .ok 0

@[simp] theorem leBytes_zero (v : Int) : leBytes 0 v = [] := rfl

theorem patch_mid (a b c d : List UInt8) (h : d.length = b.length) :
    patch (a ++ b ++ c) a.length d = a ++ d ++ c := by
  simp only [patch, List.append_assoc]
  rw [List.take_left' rfl, h, ← List.append_assoc a b c,
    List.drop_left' (by simp)]

theorem Field.size_bytes (f : Field) : f.bytes.length = f.size := by
  cases f <;> simp [Field.bytes, Field.size]

theorem Field.holds_res {L R pc off len} {f : Field} {x : Int} (h : f.res L R pc off len = .ok x) :
    f.Holds x := by
  intro n c hf; subst hf; simp [Field.res] at h; exact h.symm

/-- Resolving a serialized encoding fills its displacement and immediate fields. -/
theorem serialize_resolve {L R pc} {e : Encoding} {bytes : List UInt8}
    (h : e.serialize.resolve L pc R = .ok bytes) :
    ∃ dx ix, e.disp.res L R pc e.head.length e.size = .ok dx ∧
      e.imm.res L R pc (e.head.length + e.disp.size) e.size = .ok ix ∧
      bytes = e.head ++ leBytes e.disp.size dx ++ leBytes e.imm.size ix := by
  obtain ⟨pfx, rex, opcode, modrm, sib, disp, imm⟩ := e
  simp only [Fragment.resolve, Encoding.serialize] at h
  generalize hH : Encoding.head { pfx, rex, opcode, modrm, sib, disp, imm } = H at h ⊢
  have hsz : Encoding.size { pfx, rex, opcode, modrm, sib, disp, imm } =
      H.length + disp.size + imm.size := by simp [Encoding.size, hH]
  rw [hsz]
  cases disp <;> cases imm <;>
    simp [Field.fixups, Field.bytes, Field.size, Field.res, List.foldlM, bind_eq_ok,
      pure_eq_ok, map_eq_ok] at h ⊢
  all_goals first
    | (subst h; simp [leBytes]; done)
    | (obtain ⟨x, hx, rfl⟩ := h
       exact ⟨x, hx, by simp [patch, List.take_append, List.drop_append, leBytes_length, List.drop_eq_nil_of_le, List.take_of_length_le, Nat.add_assoc, Nat.add_sub_cancel_left]⟩)
    | (obtain ⟨x, hx, y, hy, rfl⟩ := h
       exact ⟨x, hx, y, hy, by simp [patch, List.take_append, List.drop_append, leBytes_length, List.drop_eq_nil_of_le, List.take_of_length_le, Nat.add_assoc, Nat.add_sub_cancel_left]⟩)

/-- The symbol value a fixup uses (its address, or the value of its modifier). -/
def _root_.LeanX86Asm.Encode.Fixup.sval (L : Kraken.Label → Option Int) (R : SymModifier → Kraken.Label → Option Int)
    (f : Fixup) : Except ResolveError Int :=
  match f.kind.modifier? with
  | none => match L f.symbol with | some s => pure s | none => throw (.undefined f.symbol)
  | some m => match R m f.symbol with
    | some s => pure s
    | none => throw (.undefinedModifier m f.symbol)

theorem Fixup.value_ok {L R} {pc : Int} {f : Fixup} {x : Int} (h : f.value L pc R = .ok x) :
    ∃ S, f.sval L R = .ok S ∧
      (x = if f.kind = .abs32 then (S + f.addend - (if f.kind.pcrel then pc + f.offset else 0)) % 2 ^ 64
        else signed 64 (S + f.addend - (if f.kind.pcrel then pc + f.offset else 0))) ∧
      (∀ lo hi, f.kind.range = some (lo, hi) → lo ≤ x ∧ x ≤ hi) := by
  obtain ⟨off, kind, sym, add⟩ := f
  unfold Fixup.value at h
  unfold Fixup.sval
  cases kind <;> simp only [RelocKind.modifier?, RelocKind.range, RelocKind.pcrel, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
    split at h <;>
    first
    | (cases h; done)
    | (rename_i S hS
       rw [pure_bind] at h
       refine ⟨S, by simp [hS, pure, Except.pure], ?_⟩
       first
       | (split at h
          · simp only [pure_eq_ok] at h; subst h; simp_all
          · cases h)
       | (simp only [pure_eq_ok] at h; subst h; simp [signed_signed]))

theorem signed64_emod (V : Int) : signed 64 V % 2 ^ 64 = V % 2 ^ 64 := by
  unfold signed
  exact Int.bmod_emod

/-- `Field.fixups` reduces the addend to the signed 64-bit range; resolution computes modulo
`2 ^ 64`, so the reduction does not change the value. -/
theorem emod64_add_signed (S a P : Int) : (S + signed 64 a - P) % 2 ^ 64 = (S + a - P) % 2 ^ 64 := by
  have h := signed64_emod a
  omega

theorem signed64_add_signed (S a P : Int) : signed 64 (S + signed 64 a - P) = signed 64 (S + a - P) := by
  rw [← signed_emod64 64 (Nat.le_refl _) (S + signed 64 a - P), emod64_add_signed,
    signed_emod64 64 (Nat.le_refl _)]

/-- Where `Value.eval` measures an anchored value from. -/
def anchorBase (pc : Int) (len : Nat) : Option Anchor → Int
  | none => 0
  | some .start => pc
  | some .finish => pc + len

/-- The addend adjustment of `Field.fixups`. -/
def anchorAdj (off len : Nat) : Option Anchor → Int
  | none => 0
  | some .start => off
  | some .finish => (off : Int) - len

/-- The value resolution puts in a symbolic field, against `Value.eval` of the symbol: equal,
except that `R_X86_64_32` keeps the unsigned bit pattern; and within the kind's range. -/
theorem field_res_sym {L R} {pc : Int} {off len : Nat} {kind : RelocKind} {s : Kraken.Label}
    {k : Int} {a : Option Anchor} {x : Int} (hp : kind.pcrel = a.isSome)
    (h : Field.res L R pc off len (.sym kind s k a) = .ok x) :
    ∃ X, Value.eval L R pc (pc + len) (.sym s k a kind.modifier?) = .ok X ∧
      signed 64 X = X ∧ (x = if kind = .abs32 then X % 2 ^ 64 else X) ∧
      (∀ lo hi, kind.range = some (lo, hi) → lo ≤ x ∧ x ≤ hi) := by
  simp only [Field.res, Field.fixups] at h
  obtain ⟨S, hS, hx, hr⟩ := Fixup.value_ok h
  simp only at hS hx hr
  simp only [emod64_add_signed, signed64_add_signed] at hx
  refine ⟨signed 64 (S + k - anchorBase pc len a), ?_, signed_signed 64 64 (Nat.le_refl _) _, ?_, hr⟩
  · simp only [Fixup.sval] at hS
    simp only [Value.eval]
    cases hm : kind.modifier? <;> simp only [hm] at hS ⊢
    · cases hL : L s <;> simp only [hL] at hS ⊢
      · cases hS
      · simp only [pure_eq_ok] at hS; subst hS
        cases a with
        | none => rfl
        | some a => cases a <;> rfl
    · rename_i m
      cases hR : R m s <;> simp only [hR] at hS ⊢
      · cases hS
      · simp only [pure_eq_ok] at hS; subst hS
        cases a with
        | none => rfl
        | some a => cases a <;> rfl
  · rw [hx]
    rcases a with _ | ⟨_ | _⟩ <;> simp only [Option.isSome] at hp <;>
      simp only [hp, anchorBase, ↓reduceIte, Bool.false_eq_true] <;> split <;>
      first | (rw [signed64_emod]; congr 1; omega) | (congr 1; omega)

theorem RelocKind.bytes_cases (k : RelocKind) :
    k.bytes = 1 ∨ k.bytes = 2 ∨ k.bytes = 4 ∨ k.bytes = 8 := by
  cases k <;> simp [RelocKind.bytes]

theorem signed_res (b : Nat) (hb : b ≤ 64) (X x : Int) (kind : RelocKind)
    (hx : x = if kind = .abs32 then X % 2 ^ 64 else X) : signed b x = signed b X := by
  rw [hx]; split
  · exact signed_emod64 b hb X
  · rfl

/-- The canonical value of a symbolic immediate is what the decoder reads from its field. -/
theorem imm_canon {K : ImmKind} {kind : RelocKind} {s k a} {X x : Int}
    (hw : ImmWide K (.sym kind s k a)) (h64 : signed 64 X = X)
    (hx : x = if kind = .abs32 then X % 2 ^ 64 else X)
    (hr : ∀ lo hi, kind.range = some (lo, hi) → lo ≤ x ∧ x ≤ hi) :
    K.canon X = immVal K (.sym kind s k a) x (.sym s k a kind.modifier?) := by
  have hb := RelocKind.bytes_cases kind
  cases K with
  | opsize w =>
    simp only [ImmWide] at hw
    simp only [ImmKind.canon, immVal, Field.size]
    rcases hw with hw | ⟨rfl, h4, hrange⟩
    · rw [hw, signed_res w.bits (by cases w <;> simp) X x kind hx]
    · have hne : kind ≠ .abs32 := by intro e; subst e; simp [RelocKind.range] at hrange
      simp only [hne, ite_false] at hx
      subst hx
      have := hr _ _ hrange
      rw [h4, signed_of_range 32 (by omega) x (by omega) (by omega)]
      exact h64
  | u8 =>
    simp only [ImmKind.canon, immVal]
    rw [hx]; split
    · exact (Int.emod_emod_of_dvd X (show (256 : Int) ∣ 2 ^ 64 from ⟨2 ^ 56, by decide⟩)).symm
    · rfl
  | rel =>
    simp only [ImmWide] at hw
    simp only [ImmKind.canon, immVal, Field.size]
    rcases hw with ⟨h1, hrange⟩ | ⟨h4, hrange⟩ <;>
    · have hne : kind ≠ .abs32 := by intro e; subst e; simp [RelocKind.range] at hrange
      simp only [hne, ite_false] at hx
      subst hx
      have := hr _ _ hrange
      first
      | (rw [h1, signed_of_range 8 (by omega) x (by omega) (by omega)]; exact h64)
      | (rw [h4, signed_of_range 32 (by omega) x (by omega) (by omega)]; exact h64)

/-- The resolved inverse, from the two halves. -/
theorem resolve_decode {n : NormInstr Value} {e : Encoding} {wide : Bool}
    (hdec : Decodes n e) (hf : FieldsOK wide n e) (hsz : e.size ≤ 15)
    {L R pc bytes} (h : e.serialize.resolve L pc R = .ok bytes) :
    ∃ n', NormInstr.resolve L pc (pc + e.size) n wide R = .ok n' ∧
      decodeList bytes = .ok (n', e.size) := by
  obtain ⟨dx, ix, hdx, hix, rfl⟩ := serialize_resolve h
  refine ⟨n.fill (dispVal e.disp dx) (immVal (immKind n.mnem n.size) e.imm ix), ?_, ?_⟩
  · unfold NormInstr.resolve
    rw [bind_eq_ok]
    refine ⟨n.args.map (Arg.fill (dispVal e.disp dx) (immVal (immKind n.mnem n.size) e.imm ix)),
      mapM_ok _ _ _ ?_, rfl⟩
    intro arg harg
    cases arg with
    | reg r => rfl
    | xmm x => rfl
    | imm v =>
      cases v with
      | const c => rfl
      | sym s k a md =>
        obtain ⟨⟨kind, s', k', a', hv, he, hp⟩, hw⟩ := hf.imm _ harg rfl
        cases hv
        rw [he] at hix hw ⊢
        obtain ⟨X, hX, h64, hx, hr⟩ := field_res_sym hp hix
        show (do return Arg.imm ((immKind n.mnem n.size).canon (← Value.eval L R pc (pc + e.size) _))) = _
        rw [hX]
        show Except.ok (Arg.imm _) = _
        rw [imm_canon hw h64 hx hr]
        rfl
    | mem m =>
      obtain ⟨base, index, disp, seg⟩ := m
      cases disp with
      | const c => rfl
      | sym s k a md =>
        obtain ⟨⟨kind, s', k', a', hv, he, hp⟩, hsize⟩ := hf.disp _ harg rfl
        cases hv
        rw [he] at hdx hsize ⊢
        obtain ⟨X, hX, h64, hx, hr⟩ := field_res_sym hp hdx
        simp only [hX, pure_bind, except_bind_ok]
        show Except.ok (Arg.mem { base, index, disp := if wide then X else signed 32 X, seg }) = _
        simp only [Arg.fill, Mem.map, dispVal, hsize]
        congr 3
        split
        · have hne : kind ≠ .abs32 := by
            intro e'; subst e'; simp [Field.size, RelocKind.bytes] at hsize; simp_all
          simp only [hne, ite_false] at hx
          subst hx; exact h64.symm
        · exact (signed_res 32 (by omega) X dx kind hx).symm
  · rw [decodeList_eq _ (by simp [leBytes_length]; simp [Encoding.size] at hsz; omega)]
    exact hdec dx ix (Field.holds_res hdx) (Field.holds_res hix)

end LeanX86Asm.Decode
