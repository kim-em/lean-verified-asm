/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import Kraken.X64.Sep
public import Kraken.X64.Stack
public import X86Asm.Block.Code
import all Kraken.Mem
import all Kraken.Separation

/-!
# Block copy and block set: the contracts

Proved for every size `n < 2 ^ 31`, every alignment, both move-list policies, every allowed
register assignment and every layout, for both expansions:

* `CopyArgs.spec`: from `CopyArgs.pre` (DF clear, the source bytes `bs` readable at `src`, the
  `n` destination bytes owned at `dst`, the rest of memory `R`, all separated) to
  `CopyArgs.post` (the destination holds `bs`; the source unchanged, the frame predicate `R` preserved),
  changing only
  `CopyArgs.clobbers`;
* `SetArgs.spec`: likewise from `SetArgs.pre` (the fill pattern available, `Fill.Holds`) to
  `SetArgs.post` (the destination holds `n` copies of the byte);
* `copyVerified`/`setVerified`, and the checked constructors `Block.copy`/`Block.set`, as
  `Verified` fragments.

The separating conjunction makes the source and destination disjoint, so overlapping copies are
outside the contract. Zero length is allowed (the unrolled form is then empty).

How:

* the move list tiles the block (`moves_tiles`; `Tiles.cover`, `Tiles.sorted`), and without
  misaligned accesses every move is naturally aligned (`moves_aligned`);
* one move of the unrolled copy (`move_spec`: a load into the scratch register and a store) and
  one store of the set (`store_spec`) are stepped by hand (`step_at`, `load_sep`, `store_sep`):
  `kstep` does not compute with symbolic registers; the whole unrolled forms follow by induction
  over the move list (`copyProg_spec`, `setProg_spec`), sequencing with `FragmentSpec.seq (M := X86Asm.machine)`;
* `rep movs`/`rep stos` run as one Kraken step whose effect is `MachineData.repeatString`, a
  recursion on the count; `repeat_movs`/`repeat_stos` are inductions on the count, giving the
  instruction specifications `movsPart_spec`/`stosPart_spec` (with the `movl $c, %ecx` before
  each), composed with the pointer setup (`leaPart_spec`, `fillPart_spec`) into `repCopy_spec`
  and `repSet_spec`.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open Std.ExtHashMap

@[expose] public section

open VerifiedAsm
namespace X86Asm.Block

/-- Close `P m` from `h : Q m` when `P` and `Q` are the same separating conjunction up to
associativity and commutativity. -/
macro "sep_ac" h:term : tactic => `(tactic| (refine cast (congrFun ?_ _) $h; ac_rfl))

/-! ## Registers -/

theorem get64_set64_self (regs : Reg64s) (r : Reg64) (v : BitVec 64) :
    (regs.set64 r v).get64 r = v := by
  cases r <;> rfl

theorem get64_set64_ne (regs : Reg64s) {r r' : Reg64} (v : BitVec 64) (h : r' ≠ r) :
    (regs.set64 r v).get64 r' = regs.get64 r' := by
  cases r <;> cases r' <;> first | exact absurd rfl h | rfl

theorem get64_set_ne (regs : Reg64s) {r r' : Reg64} {w : Width} (v : w.type) (h : r' ≠ r) :
    (regs.set (.low r w) v).get64 r' = regs.get64 r' := by
  cases w <;> exact get64_set64_ne _ _ h

theorem get_low64 (regs : Reg64s) (r : Reg64) : regs.get (.low r .W64) = regs.get64 r := by
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop]

theorem replaceLow_take {n : Nat} (o : BitVec 64) (v : BitVec n) (hn : n ≤ 64) :
    (o.replaceLow v).extractLsb' 0 n = v := by
  unfold BitVec.replaceLow
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_setWidth, Nat.zero_add]
  rw [show (o.drop n).append v = (o.drop n) ++ v from rfl, BitVec.getLsbD_append]
  simp [hi, show i < 64 by omega]

theorem get_set_self (regs : Reg64s) (r : Reg64) (w : Width) (v : w.type) :
    (regs.set (.low r w) v).get (.low r w) = v := by
  cases w <;> simp only [Reg64s.set, Reg64s.get, Reg.base, Reg.offset,
    BitVec.take, BitVec.drop, Width.bits, get64_set64_self, Nat.sub_zero,
    BitVec.extractLsb'_eq_self]
  · exact replaceLow_take (n := 8) _ _ (by decide)
  · exact replaceLow_take (n := 16) _ _ (by decide)
  · ext i hi; simp [hi]; omega

/-- Agreement outside `gprs := rs` from register-wise equality. -/
theorem agree_gprs {rs : List Reg64} {s s' : MachineData}
    (hr : ∀ r, r ∉ rs → s'.regs.get64 r = s.regs.get64 r) (hz : s'.zmms = s.zmms)
    (hs : s'.status = s.status) (hd : s'.df = s.df) (hf : s'.fsBase = s.fsBase)
    (hg : s'.gsBase = s.gsBase) : ({ gprs := rs } : Clobbers).Agree s s' :=
  ⟨hr, fun _ _ => by rw [hz], fun _ => hs, fun _ => hd, hf, hg⟩

theorem agree_union_self {c : Clobbers} {s s' : MachineData} (h : (c ∪ c).Agree s s') :
    c.Agree s s' :=
  Clobbers.Agree.mono (a := c ∪ c)
    ⟨fun r hr => by simpa using hr, fun v hv => by simpa using hv, fun h => by simpa using h,
      fun h => by simpa using h⟩ h

/-! ## Addresses and bytes -/

theorem ofInt_bmod64 (k : Int) : BitVec.ofInt 64 (k.bmod (2 ^ 64)) = BitVec.ofInt 64 k := by
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_ofInt]

/-- The effective address of `disp + o(%base)`. -/
theorem interp_at {L : Kraken.Labels} {R : SymbolResolver} (s : MachineData) (a : Addr)
    (o : Nat) (p : Std.Rco Int64) :
    @AddrExpr.interp L R ⟨.W64⟩ (a.at o) s.regs p = a.val s + BitVec.ofNat 64 o := by
  simp [Addr.at, AddrExpr.interp, ConstExpr.interp!, Addr.val,
    BitVec.toAddressSize, BitVec.take, BitVec.signed]
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt, show Int64.size = 2 ^ 64 from rfl, ofInt_bmod64,
    BitVec.ofInt_add, BitVec.add_assoc]
  simp

/-- The operand `disp + o(%base)` denotes `a.val s + o`. -/
theorem linear_at {L : Kraken.Labels} {R : SymbolResolver} (s : MachineData) (a : Addr)
    (o : Nat) (p : Std.Rco Int64) :
    @MachineData.linear ⟨.W64⟩ s (a.at o).seg (@AddrExpr.interp L R ⟨.W64⟩ (a.at o) s.regs p) =
      a.val s + BitVec.ofNat 64 o := by
  rw [interp_at]
  simp [MachineData.linear, Addr.at]

theorem add_ofNat_add (A : BitVec 64) (o k : Nat) :
    A + BitVec.ofNat 64 o + BitVec.ofNat 64 k = A + BitVec.ofNat 64 (o + k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- Storing what a `w`-byte load of `cs` read writes `cs` back. -/
theorem toBytes_ofInt_ofBytes (w : Width) (cs : List UInt8) (h : cs.length = w.bytes) :
    Int.toBytes w.bytes (BitVec.ofInt w.bits (Int.ofBytes cs)).toInt = cs := by
  rw [BitVec.toInt_ofInt]
  cases w
  · exact Int.toBytes_bmod_ofBytes 1 cs h
  · exact Int.toBytes_bmod_ofBytes 2 cs h
  · exact Int.toBytes_bmod_ofBytes 4 cs h
  · exact Int.toBytes_bmod_ofBytes 8 cs h

theorem get_low (regs : Reg64s) (r : Reg64) (w : Width) :
    regs.get (.low r w) = (regs.get64 r).extractLsb' 0 w.bits := by
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop]

theorem extract_ofInt (x : Int) (w : Width) :
    (BitVec.ofInt 64 x).extractLsb' 0 w.bits = BitVec.ofInt w.bits x := by
  apply BitVec.eq_of_toNat_eq
  cases w <;> simp [BitVec.toNat_ofInt, BitVec.extractLsb'_toNat] <;> omega

/-- The low `w` bytes of `rep8 b` are `w` copies of `b`. -/
theorem fill_bytes (b : UInt8) (w : Width) :
    Int.toBytes w.bytes ((rep8 b).extractLsb' 0 w.bits).toInt = List.replicate w.bytes b := by
  rw [rep8, extract_ofInt,
    BitVec.ofInt_ofBytes_take w.bits w.bytes (by cases w <;> rfl), List.take_replicate,
    show min w.bytes 8 = w.bytes by cases w <;> rfl]
  exact toBytes_ofInt_ofBytes w _ List.length_replicate

/-- `rep8 b` is the byte times `0x0101010101010101`. -/
theorem rep8_eq (b : UInt8) : rep8 b = BitVec.ofNat 64 (b.toNat * 0x0101010101010101) := by
  apply BitVec.eq_of_toNat_eq
  have := b.toNat_lt
  simp [rep8, Int.ofBytes, List.replicate, BitVec.toNat_ofInt]
  omega

theorem eq_nil_At (a : BitVec 64) : Eq (([] : List UInt8).At a) = emp := by
  funext m
  apply propext
  simp only [emp, List.At, List.mapIdx_nil, Std.ExtHashMap.ofList_nil]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- Split the bytes at `a` after `k` of them. -/
theorem At_split (cs : List UInt8) (k : Nat) (a : BitVec 64) (hk : k ≤ cs.length)
    (hl : cs.length ≤ 2 ^ 64) :
    Eq (cs.At a) = Eq ((cs.take k).At a) ⋆ Eq ((cs.drop k).At (a + BitVec.ofNat 64 k)) := by
  have h := Mem.At_append_sep (cs.take k) (cs.drop k) a (by simp; omega)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hk] at h
  exact h

/-! ## The move list tiles the block -/

theorem Tiles.le : ∀ {o e : Nat} {ms : List (Nat × Width)}, Tiles o ms e → o ≤ e
  | _, _, [], h => Nat.le_of_eq h
  | _, _, (_, w) :: _, ⟨_, h⟩ => Nat.le_trans (Nat.le_add_right _ w.bytes) (Tiles.le h)

/-- A tiling covers exactly `[o, e)`. -/
theorem Tiles.cover : ∀ {o e : Nat} {ms : List (Nat × Width)}, Tiles o ms e → ∀ i : Nat,
    (o ≤ i ∧ i < e) ↔ ∃ m ∈ ms, m.1 ≤ i ∧ i < m.1 + m.2.bytes
  | _, _, [], h, i => by simp only [Tiles] at h; subst h; simp
  | o, e, (p, w) :: ms, ⟨hp, h⟩, i => by
    have ih := Tiles.cover h i
    have hle := Tiles.le h
    subst hp
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · intro hi
      by_cases hlt : i < p + w.bytes
      · exact .inl ⟨hi.1, hlt⟩
      · exact .inr (ih.mp ⟨by omega, hi.2⟩)
    · rintro (hi | hi)
      · exact ⟨hi.1, by omega⟩
      · have := ih.mpr hi; omega

/-- The moves of a tiling are in increasing order and disjoint. -/
theorem Tiles.sorted : ∀ {o e : Nat} {ms : List (Nat × Width)}, Tiles o ms e →
    ms.Pairwise (fun a b => a.1 + a.2.bytes ≤ b.1)
  | _, _, [], _ => .nil
  | _, _, (p, w) :: ms, ⟨hp, h⟩ => by
    refine .cons (fun b hb => ?_) (Tiles.sorted h)
    have := (Tiles.cover h b.1).mpr ⟨b, hb, Nat.le_refl _, by cases b.2 <;> simp⟩
    simp only; omega

theorem Width.bytes_pos (w : Width) : 0 < w.bytes := by cases w <;> decide

theorem pickWidth_le (align : Nat) (mis : Bool) (o rem : Nat) (h : 0 < rem) :
    (pickWidth align mis o rem).bytes ≤ rem := by
  unfold pickWidth
  dsimp only
  split
  · rename_i h8; simp only [Bool.and_eq_true, decide_eq_true_eq] at h8; exact h8.1
  · split
    · rename_i h4; simp only [Bool.and_eq_true, decide_eq_true_eq] at h4; exact h4.1
    · split
      · rename_i h2; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.1
      · exact h

theorem movesAux_tiles (align : Nat) (mis : Bool) :
    ∀ (fuel o rem : Nat), rem ≤ fuel → Tiles o (movesAux align mis fuel o rem) (o + rem)
  | 0, o, rem, h => by
    simp only [movesAux, Tiles]; omega
  | fuel + 1, o, rem, h => by
    simp only [movesAux]
    split
    · simp only [Tiles]; omega
    · rename_i h0
      have hle := pickWidth_le align mis o rem (by omega)
      have hpos := Width.bytes_pos (pickWidth align mis o rem)
      refine ⟨rfl, ?_⟩
      have := movesAux_tiles align mis fuel (o + (pickWidth align mis o rem).bytes)
        (rem - (pickWidth align mis o rem).bytes) (by omega)
      rwa [show o + (pickWidth align mis o rem).bytes + (rem - (pickWidth align mis o rem).bytes)
        = o + rem by omega] at this

/-- **The move list tiles `[0, n)`.** -/
theorem moves_tiles (n align : Nat) (mis : Bool) : Tiles 0 (moves n align mis) n := by
  have := movesAux_tiles align mis n 0 n (Nat.le_refl _)
  rwa [Nat.zero_add] at this

/-- Without misaligned accesses, every move is naturally aligned relative to the block (so
absolutely, for `align`-aligned addresses). -/
theorem moves_aligned (n align : Nat) :
    ∀ m ∈ moves n align false, align % m.2.bytes = 0 ∧ m.1 % m.2.bytes = 0 := by
  suffices ∀ fuel o rem, ∀ m ∈ movesAux align false fuel o rem,
      align % m.2.bytes = 0 ∧ m.1 % m.2.bytes = 0 from this n 0 n
  intro fuel
  induction fuel with
  | zero => intro o rem m hm; simp [movesAux] at hm
  | succ fuel ih =>
    intro o rem m hm
    simp only [movesAux] at hm
    split at hm
    · simp at hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · simp only [pickWidth]
        split
        · rename_i h; simp only [Bool.and_eq_true] at h; simpa using h.2
        · split
          · rename_i h; simp only [Bool.and_eq_true] at h; simpa using h.2
          · split
            · rename_i h; simp only [Bool.and_eq_true] at h; simpa using h.2
            · exact ⟨Nat.mod_one _, Nat.mod_one _⟩
      · exact ih _ _ m hm

/-! ## Label-closedness -/

theorem usedLabels_append' (p q : _root_.Program) :
    (p ++ q).usedLabels = p.usedLabels ++ q.usedLabels := by
  simp [Program.usedLabels]

theorem closed_nil {p : _root_.Program} (h : p.usedLabels = []) :
    p.usedLabels ⊆ Kraken.Program.labels p := by
  rw [h]; intro _ h; cases h

theorem usedLabels_copyProg (src dst : Addr) (sc : Reg64) :
    ∀ ms, (copyProg src dst sc ms).usedLabels = []
  | [] => rfl
  | (_, _) :: ms => by
    rw [copyProg, usedLabels_append', usedLabels_copyProg src dst sc ms]; rfl

theorem usedLabels_setProg (r : Reg64) (dst : Addr) :
    ∀ ms, (setProg r dst ms).usedLabels = []
  | [] => rfl
  | (_, _) :: ms => by
    rw [setProg, ← List.singleton_append, usedLabels_append', usedLabels_setProg r dst ms]; rfl

/-! ## The unrolled copy -/

/-- **One move** `(o, w)` of the unrolled copy: the `w` bytes `cs` at `A + o` are copied to the
owned bytes at `B + o`; only the scratch register changes. -/
theorem move_spec (w : Width) (src dst : Addr) (sc : Reg64) (o : Nat)
    [l : WellFormedLayout [loadInstr w src o sc, storeInstr w sc dst o]]
    (A B : BitVec 64) (cs : List UInt8) (hcs : cs.length = w.bytes) (F : Mem 64 → Prop)
    (hdst : sc ≠ dst.base) :
    FragmentSpec [loadInstr w src o sc, storeInstr w sc dst o]
      (fun s => src.val s = A ∧ dst.val s = B ∧
        (s.dmem =⋆ Eq (cs.At (A + .ofNat 64 o)) ⋆ Owned w.bytes (B + .ofNat 64 o) ⋆ F))
      (fun s s' => (s'.dmem =⋆ Eq (cs.At (A + .ofNat 64 o)) ⋆ Eq (cs.At (B + .ofNat 64 o)) ⋆ F) ∧
        ({ gprs := [sc] } : Clobbers).Agree s s') := by
  rintro s ⟨hA, hB, hm⟩
  change Eventually (step1 _) _ ⟨s, (_ : _root_.Program).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine step_at (k := 0)
    (d := .instr (.regular .W64 w (.mov (.reg (.low sc w)) (.regOrMem (.mem (src.at o)))) false))
    rfl ?_
  simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
    Operand.interp, RegOrMem.interp]
  rw [linear_at s src o, hA]
  rw [sep_assoc] at hm
  rw [load_sep s _ w _ cs _ hm hcs, Kraken.Effects.All_require_read_access]
  simp only [MachineData.set, MachineData.setReg, Kraken.Effects.All]
  refine step_at (k := 1)
    (d := .instr (.regular .W64 w (.mov (.mem (dst.at o)) (.regOrMem (.reg (.low sc w)))) false))
    rfl ?_
  simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
    Operand.interp, RegOrMem.interp, MachineData.set]
  rw [linear_at, get_set_self]
  have hB1 : dst.val
      { s with regs := s.regs.set (Reg.low sc w) (BitVec.ofInt w.bits (Int.ofBytes cs)) } = B := by
    simp only [Addr.val, get64_set_ne _ _ (Ne.symm hdst)]; exact hB
  rw [hB1]
  have hm2 : s.dmem =⋆ Owned w.bytes (B + BitVec.ofNat 64 o) ⋆
      (Eq (cs.At (A + BitVec.ofNat 64 o)) ⋆ F) := by
    sep_ac hm
  obtain ⟨bs, hbs, hm3⟩ := Owned.elim hm2
  rw [store_sep { s with regs := s.regs.set (Reg.low sc w) (BitVec.ofInt w.bits (Int.ofBytes cs)) }
    _ w _ _ bs _ hm3 hbs, Kraken.Effects.All_require_write_access]
  have hst := Mem.storeInt_sep _ w.bytes bs _ _ ⟨hm3, hbs⟩
    (BitVec.ofInt w.bits (Int.ofBytes cs)).toInt
  rw [toBytes_ofInt_ofBytes w cs hcs] at hst
  refine .done _ ⟨rfl, ?_, ?_⟩
  · sep_ac hst
  · exact agree_gprs (fun r hr => get64_set_ne _ _ (fun h => hr (h ▸ List.mem_singleton_self _)))
      rfl rfl rfl rfl rfl

/-- **The unrolled copy**, for any tiling `ms` of `[o, e)`: the bytes `cs` at `A + o` are
copied to the owned `[B + o, B + e)`, by induction over the moves. -/
theorem copyProg_spec (src dst : Addr) (sc : Reg64) (hs : sc ≠ src.base) (hd : sc ≠ dst.base) :
    ∀ (ms : List (Nat × Width)) (o e : Nat), Tiles o ms e → e ≤ 2 ^ 64 →
    ∀ (A B : BitVec 64) (cs : List UInt8), cs.length = e - o → ∀ (F : Mem 64 → Prop)
      [WellFormedLayout (copyProg src dst sc ms)],
    FragmentSpec (copyProg src dst sc ms)
      (fun s => src.val s = A ∧ dst.val s = B ∧
        (s.dmem =⋆ Eq (cs.At (A + .ofNat 64 o)) ⋆ Owned (e - o) (B + .ofNat 64 o) ⋆ F))
      (fun s s' => (s'.dmem =⋆ Eq (cs.At (A + .ofNat 64 o)) ⋆ Eq (cs.At (B + .ofNat 64 o)) ⋆ F) ∧
        ({ gprs := [sc] } : Clobbers).Agree s s')
  | [], o, e, ht, _, A, B, cs, hcs, F, l => by
    simp only [Tiles] at ht
    subst ht
    rw [Nat.sub_self, List.length_eq_zero_iff] at hcs
    subst hcs
    refine FragmentSpec.weaken (M := X86Asm.machine) (FragmentSpec.nil (M := X86Asm.machine) (l := l) _) (fun _ h => h) ?_
    rintro s s' ⟨-, -, hm⟩ rfl
    refine ⟨?_, Clobbers.Agree.refl _ _⟩
    rw [Nat.sub_self, Owned.zero] at hm
    simp only [eq_nil_At] at hm ⊢
    exact hm
  | (p, w) :: ms, o, e, ⟨hp, ht⟩, he, A, B, cs, hcs, F, l => by
    subst hp
    have hle := Tiles.le ht
    have hw : w.bytes ≤ cs.length := by omega
    letI : WellFormedLayout ([loadInstr w src p sc, storeInstr w sc dst p] ++
      copyProg src dst sc ms) := l
    change @FragmentSpec ([loadInstr w src p sc, storeInstr w sc dst p] ++ copyProg src dst sc ms)
      l _ _
    have hsplitA := At_split cs w.bytes (A + .ofNat 64 p) hw (by omega)
    have hsplitB : Owned (e - p) (B + .ofNat 64 p) =
        Owned w.bytes (B + .ofNat 64 p) ⋆ Owned (e - (p + w.bytes)) (B + .ofNat 64 (p + w.bytes)) := by
      rw [show e - p = w.bytes + (e - (p + w.bytes)) by omega, Owned.split _ _ _ (by omega),
        add_ofNat_add]
    rw [add_ofNat_add] at hsplitA
    have hc1 : (cs.take w.bytes).length = w.bytes := by
      rw [List.length_take, Nat.min_eq_left hw]
    have hc2 : (cs.drop w.bytes).length = e - (p + w.bytes) := by
      rw [List.length_drop]; omega
    have h1 := move_spec w src dst sc p (l := layoutLeft l) A B (cs.take w.bytes) hc1
        (Eq ((cs.drop w.bytes).At (A + BitVec.ofNat 64 (p + w.bytes))) ⋆
          Owned (e - (p + w.bytes)) (B + BitVec.ofNat 64 (p + w.bytes)) ⋆ F) hd
    refine FragmentSpec.seq (M := X86Asm.machine) (closed_nil rfl) (closed_nil (usedLabels_copyProg _ _ _ _))
      (@FragmentSpec.weaken X86Asm.machine _ (layoutLeft l) _ _ _ _ h1 (fun s ⟨hA, hB, hm⟩ => ⟨hA, hB, by
        rw [hsplitA, hsplitB] at hm; sep_ac hm⟩) (fun _ _ _ h => h)) ?_
    rintro s ⟨hA, hB, hm⟩
    have ih := @copyProg_spec src dst sc hs hd ms (p + w.bytes) e ht he A B (cs.drop w.bytes) hc2
      (Eq ((cs.take w.bytes).At (A + .ofNat 64 p)) ⋆ Eq ((cs.take w.bytes).At (B + .ofNat 64 p)) ⋆ F)
      (layoutRight l)
    refine FragmentSpec.weaken (M := X86Asm.machine) ih ?_ ?_
    · rintro s' ⟨hm', hag⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [Addr.val, hag.1 src.base (fun h => hs (List.mem_singleton.mp h).symm)]
        exact hA
      · simp only [Addr.val, hag.1 dst.base (fun h => hd (List.mem_singleton.mp h).symm)]
        exact hB
      · sep_ac hm'
    · rintro s' s'' ⟨-, hag⟩ ⟨hm'', hag'⟩
      refine ⟨?_, agree_union_self (hag.trans hag')⟩
      rw [hsplitA] at hm ⊢
      rw [hsplitB] at hm
      have hsplitB' := At_split cs w.bytes (B + .ofNat 64 p) hw (by omega)
      rw [add_ofNat_add] at hsplitB'
      rw [hsplitB']
      sep_ac hm''

/-! ## The unrolled set -/

/-- **One store** `(o, w)` of the unrolled set from `%r`, which holds `rep8 b`. -/
theorem store_spec (w : Width) (r : Reg64) (dst : Addr) (o : Nat)
    [l : WellFormedLayout [storeInstr w r dst o]] (B : BitVec 64) (b : UInt8) (F : Mem 64 → Prop) :
    FragmentSpec [storeInstr w r dst o]
      (fun s => dst.val s = B ∧ s.regs.get64 r = rep8 b ∧
        (s.dmem =⋆ Owned w.bytes (B + .ofNat 64 o) ⋆ F))
      (fun s s' => (s'.dmem =⋆ Eq ((List.replicate w.bytes b).At (B + .ofNat 64 o)) ⋆ F) ∧
        ({} : Clobbers).Agree s s') := by
  rintro s ⟨hB, hr, hm⟩
  change Eventually (step1 _) _ ⟨s, (_ : _root_.Program).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine step_at (k := 0)
    (d := .instr (.regular .W64 w (.mov (.mem (dst.at o)) (.regOrMem (.reg (.low r w)))) false))
    rfl ?_
  simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
    Operand.interp, RegOrMem.interp, MachineData.set]
  rw [linear_at, hB, get_low, hr]
  obtain ⟨bs, hbs, hm3⟩ := Owned.elim hm
  rw [store_sep s _ w _ _ bs _ hm3 hbs, Kraken.Effects.All_require_write_access]
  have hst := Mem.storeInt_sep _ w.bytes bs _ _ ⟨hm3, hbs⟩ ((rep8 b).extractLsb' 0 w.bits).toInt
  rw [fill_bytes] at hst
  exact .done _ ⟨rfl, hst, agree_gprs (fun _ _ => rfl) rfl rfl rfl rfl rfl⟩

/-- **The unrolled stores** for any tiling `ms` of `[o, e)`, from `%r` holding `rep8 b`, by
induction over the moves. -/
theorem setProg_spec (r : Reg64) (dst : Addr) :
    ∀ (ms : List (Nat × Width)) (o e : Nat), Tiles o ms e → e ≤ 2 ^ 64 →
    ∀ (B : BitVec 64) (b : UInt8) (F : Mem 64 → Prop) [WellFormedLayout (setProg r dst ms)],
    FragmentSpec (setProg r dst ms)
      (fun s => dst.val s = B ∧ s.regs.get64 r = rep8 b ∧
        (s.dmem =⋆ Owned (e - o) (B + .ofNat 64 o) ⋆ F))
      (fun s s' => (s'.dmem =⋆ Eq ((List.replicate (e - o) b).At (B + .ofNat 64 o)) ⋆ F) ∧
        ({} : Clobbers).Agree s s')
  | [], o, e, ht, _, B, b, F, l => by
    simp only [Tiles] at ht
    subst ht
    refine FragmentSpec.weaken (M := X86Asm.machine) (FragmentSpec.nil (M := X86Asm.machine) (l := l) _) (fun _ h => h) ?_
    rintro s s' ⟨-, -, hm⟩ rfl
    refine ⟨?_, Clobbers.Agree.refl _ _⟩
    rw [Nat.sub_self, Owned.zero] at hm
    simp only [Nat.sub_self, List.replicate_zero, eq_nil_At]
    exact hm
  | (p, w) :: ms, o, e, ⟨hp, ht⟩, he, B, b, F, l => by
    subst hp
    have hle := Tiles.le ht
    let l' : WellFormedLayout ([storeInstr w r dst p] ++ setProg r dst ms) := l
    change @FragmentSpec ([storeInstr w r dst p] ++ setProg r dst ms) l' _ _
    have hsplitB : Owned (e - p) (B + .ofNat 64 p) =
        Owned w.bytes (B + .ofNat 64 p) ⋆ Owned (e - (p + w.bytes)) (B + .ofNat 64 (p + w.bytes)) := by
      rw [show e - p = w.bytes + (e - (p + w.bytes)) by omega, Owned.split _ _ _ (by omega),
        add_ofNat_add]
    have hsplitR : Eq ((List.replicate (e - p) b).At (B + .ofNat 64 p)) =
        Eq ((List.replicate w.bytes b).At (B + .ofNat 64 p)) ⋆
          Eq ((List.replicate (e - (p + w.bytes)) b).At (B + .ofNat 64 (p + w.bytes))) := by
      rw [show e - p = w.bytes + (e - (p + w.bytes)) by omega, ← List.replicate_append_replicate,
        Mem.At_append_sep _ _ _ (by rw [List.length_replicate, List.length_replicate]; omega),
        List.length_replicate, add_ofNat_add]
    have h1 := store_spec w r dst p (l := layoutLeft l') B b
      (Owned (e - (p + w.bytes)) (B + BitVec.ofNat 64 (p + w.bytes)) ⋆ F)
    refine FragmentSpec.seq (M := X86Asm.machine) (l := l') (closed_nil rfl) (closed_nil (usedLabels_setProg _ _ _))
      (@FragmentSpec.weaken X86Asm.machine _ (layoutLeft l') _ _ _ _ h1 (fun s ⟨hB, hr, hm⟩ => ⟨hB, hr, by
        rw [hsplitB] at hm; sep_ac hm⟩) (fun _ _ _ h => h)) ?_
    rintro s ⟨hB, hr, hm⟩
    have ih := @setProg_spec r dst ms (p + w.bytes) e ht he B b
      (Eq ((List.replicate w.bytes b).At (B + .ofNat 64 p)) ⋆ F) (layoutRight l')
    refine FragmentSpec.weaken (M := X86Asm.machine) ih ?_ ?_
    · rintro s' ⟨hm', hag⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [Addr.val, hag.1 dst.base (fun h => by cases h)]; exact hB
      · rw [hag.1 r (fun h => by cases h)]; exact hr
      · sep_ac hm'
    · rintro s' s'' ⟨-, hag⟩ ⟨hm'', hag'⟩
      refine ⟨?_, agree_union_self (hag.trans hag')⟩
      rw [hsplitR]
      sep_ac hm''

/-- `movabsq $v, %t`. -/
theorem movImm_spec (v : Int64) (t : Reg64) [l : WellFormedLayout [movImm v t]] :
    FragmentSpec [movImm v t] (fun _ => True)
      (fun s s' => s'.regs.get64 t = v.toBitVec ∧ s'.dmem = s.dmem ∧
        ({ gprs := [t] } : Clobbers).Agree s s') := by
  intro s _
  change Eventually (step1 _) _ ⟨s, (_ : _root_.Program).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine step_at (k := 0)
    (d := .instr (.regular .W64 .W64 (.mov (.reg (.low t .W64)) (.imm (.int64 v))) false))
    rfl ?_
  simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
    Operand.interp, MachineData.set, MachineData.setReg, ConstExpr.interp!]
  refine .done _ ⟨rfl, ?_, rfl, agree_gprs (fun r hr => ?_) rfl rfl rfl rfl rfl⟩
  · simp [Reg64s.set, get64_set64_self, BitVec.truncate]
  · exact get64_set_ne _ _ (fun h => hr (h ▸ List.mem_singleton_self _))

/-- `movq %r, %t`. -/
theorem movReg_spec (r t : Reg64) [l : WellFormedLayout [movReg r t]] :
    FragmentSpec [movReg r t] (fun _ => True)
      (fun s s' => s'.regs.get64 t = s.regs.get64 r ∧ s'.dmem = s.dmem ∧
        ({ gprs := [t] } : Clobbers).Agree s s') := by
  intro s _
  change Eventually (step1 _) _ ⟨s, (_ : _root_.Program).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine step_at (k := 0)
    (d := .instr (.regular .W64 .W64 (.mov (.reg (.low t .W64)) (.regOrMem (.reg (.low r .W64))))
      false)) rfl ?_
  simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
    Operand.interp, RegOrMem.interp, MachineData.set, MachineData.setReg]
  refine .done _ ⟨rfl, ?_, rfl, agree_gprs (fun r hr => ?_) rfl rfl rfl rfl rfl⟩
  · simp [Reg64s.set, get64_set64_self, get_low64]
  · exact get64_set_ne _ _ (fun h => hr (h ▸ List.mem_singleton_self _))

/-! ## The rep forms -/

/-- One `movs{w}` step with DF clear, as `Operation.interp` defines it. -/
def movsStep [AddressSize] (w : Width) (s : MachineData) (next : MachineData → Effects) : Effects :=
  s.load (s.stringPtr .rsi) w fun v s =>
    s.store (s.stringPtr .rdi) v fun s => next ((s.stepString .rsi w.bytes).stepString .rdi w.bytes)

theorem stringPtr64 (s : MachineData) (r : Reg64) :
    @MachineData.stringPtr ⟨.W64⟩ s r = s.regs.get64 r := by
  simp [MachineData.stringPtr, get_low64]

theorem stepString64 (s : MachineData) (r : Reg64) (n : Int) :
    @MachineData.stepString ⟨.W64⟩ s r n =
      { s with regs := s.regs.set64 r (s.regs.get64 r + BitVec.ofInt 64 n) } := by
  simp [MachineData.stepString, get_low64, Reg64s.set]

theorem rcx_step (x : BitVec 64) (c : Nat) :
    x + BitVec.ofInt 64 (-1) - BitVec.ofNat 64 c = x - BitVec.ofNat 64 (c + 1) := by
  rw [BitVec.ofNat_add]; simp; grind

theorem mem3 {r : Reg64} (h : r ∉ [Reg64.rsi, .rdi, .rcx]) : r ≠ .rsi ∧ r ≠ .rdi ∧ r ≠ .rcx := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h; exact h

/-- One string step's register updates: `%rsi` and `%rdi` by `d`, `%rcx` down by one. -/
theorem movs_regs (s : MachineData) (d : Int) :
    let t := @MachineData.stepString ⟨.W64⟩ (@MachineData.stepString ⟨.W64⟩
      (@MachineData.stepString ⟨.W64⟩ s .rsi d) .rdi d) .rcx (-1)
    t.regs.get64 .rsi = s.regs.get64 .rsi + BitVec.ofInt 64 d ∧
    t.regs.get64 .rdi = s.regs.get64 .rdi + BitVec.ofInt 64 d ∧
    t.regs.get64 .rcx = s.regs.get64 .rcx + BitVec.ofInt 64 (-1) ∧
    ({ gprs := [.rsi, .rdi, .rcx] } : Clobbers).Agree s t ∧ t.dmem = s.dmem := by
  simp only [stepString64]
  refine ⟨rfl, rfl, rfl, agree_gprs (fun r hr => ?_) rfl rfl rfl rfl rfl, by first | rfl | trivial⟩
  obtain ⟨h1, h2, h3⟩ := mem3 hr
  simp only [get64_set64_ne _ _ h1, get64_set64_ne _ _ h2, get64_set64_ne _ _ h3]

theorem repeat_movs (w : Width) (next : MachineData → Effects) (post : MachineState → Prop) :
    ∀ (c : Nat) (s : MachineData) (A B : BitVec 64) (cs : List UInt8) (F : Mem 64 → Prop),
    s.regs.get64 .rsi = A → s.regs.get64 .rdi = B → cs.length = c * w.bytes →
    c * w.bytes ≤ 2 ^ 64 →
    (s.dmem =⋆ Eq (cs.At A) ⋆ Owned (c * w.bytes) B ⋆ F) →
    (∀ s', (s'.dmem =⋆ Eq (cs.At A) ⋆ Eq (cs.At B) ⋆ F) →
      s'.regs.get64 .rsi = A + .ofNat 64 (c * w.bytes) →
      s'.regs.get64 .rdi = B + .ofNat 64 (c * w.bytes) →
      s'.regs.get64 .rcx = s.regs.get64 .rcx - .ofNat 64 c →
      ({ gprs := [.rsi, .rdi, .rcx] } : Clobbers).Agree s s' → (next s').All post) →
    (@MachineData.repeatString ⟨.W64⟩ (@movsStep ⟨.W64⟩ w) c s next).All post
  | 0, s, A, B, cs, F, hA, hB, hcs, _, hm, hnext => by
    rw [Nat.zero_mul, List.length_eq_zero_iff] at hcs
    subst hcs
    refine hnext s ?_ (by simp [hA]) (by simp [hB]) (by simp) (Clobbers.Agree.refl _ _)
    rw [Nat.zero_mul, Owned.zero] at hm
    simp only [eq_nil_At] at hm ⊢
    exact hm
  | c + 1, s, A, B, cs, F, hA, hB, hcs, hle, hm, hnext => by
    have hw : w.bytes ≤ cs.length := by rw [hcs, Nat.succ_mul]; omega
    have hc1 : (cs.take w.bytes).length = w.bytes := by
      rw [List.length_take, Nat.min_eq_left hw]
    have hc2 : (cs.drop w.bytes).length = c * w.bytes := by
      rw [List.length_drop, hcs, Nat.succ_mul]; omega
    have hsA := At_split cs w.bytes A hw (by omega)
    have hsB : Owned ((c + 1) * w.bytes) B =
        Owned w.bytes B ⋆ Owned (c * w.bytes) (B + .ofNat 64 w.bytes) := by
      rw [Nat.succ_mul, Nat.add_comm, Owned.split _ _ _ (by rw [Nat.succ_mul] at hle; omega)]
    rw [hsA, hsB] at hm
    simp only [MachineData.repeatString, movsStep, stringPtr64, hA]
    have hm1 : s.dmem =⋆ Eq ((cs.take w.bytes).At A) ⋆
        (Eq ((cs.drop w.bytes).At (A + .ofNat 64 w.bytes)) ⋆ Owned w.bytes B ⋆
          Owned (c * w.bytes) (B + .ofNat 64 w.bytes) ⋆ F) := by sep_ac hm
    rw [load_sep s _ w _ _ _ hm1 hc1, Kraken.Effects.All_require_read_access]
    simp only [hB]
    have hm2 : s.dmem =⋆ Owned w.bytes B ⋆
        (Eq ((cs.take w.bytes).At A) ⋆ Eq ((cs.drop w.bytes).At (A + .ofNat 64 w.bytes)) ⋆
          Owned (c * w.bytes) (B + .ofNat 64 w.bytes) ⋆ F) := by sep_ac hm
    obtain ⟨bs, hbs, hm3⟩ := Owned.elim hm2
    rw [store_sep s _ w _ _ bs _ hm3 hbs, Kraken.Effects.All_require_write_access]
    have hst := Mem.storeInt_sep _ w.bytes bs _ _ ⟨hm3, hbs⟩
      (BitVec.ofInt w.bits (Int.ofBytes (cs.take w.bytes))).toInt
    rw [toBytes_ofInt_ofBytes w _ hc1] at hst
    obtain ⟨r1, r2, r3, ag, dm⟩ := movs_regs { s with dmem := (Mem.storeInt s.dmem B w.bytes
      (BitVec.ofInt w.bits (Int.ofBytes (cs.take w.bytes))).toInt) } w.bytes
    refine repeat_movs w next post c _ (A + .ofNat 64 w.bytes) (B + .ofNat 64 w.bytes)
      (cs.drop w.bytes)
      (Eq ((cs.take w.bytes).At A) ⋆ Eq ((cs.take w.bytes).At B) ⋆ F)
      (by rw [r1]; simp [hA]) (by rw [r2]; simp [hB])
      hc2 (by rw [Nat.succ_mul] at hle; omega) (by rw [dm]; sep_ac hst) ?_
    intro s' hm' hA' hB' hC' hag'
    have hsB' := At_split cs w.bytes B hw (by omega)
    refine hnext s' ?_ ?_ ?_ ?_ ?_
    · rw [hsA, hsB']; sep_ac hm'
    · rw [hA', add_ofNat_add, Nat.succ_mul, Nat.add_comm]
    · rw [hB', add_ofNat_add, Nat.succ_mul, Nat.add_comm]
    · rw [hC', r3, rcx_step]
    · exact agree_union_self (ag.trans hag')

theorem agree_trans_gprs {a b c : List Reg64} {s s' s'' : MachineData}
    (h₁ : ({ gprs := a } : Clobbers).Agree s s') (h₂ : ({ gprs := b } : Clobbers).Agree s' s'')
    (h : ∀ r, r ∈ a ∨ r ∈ b → r ∈ c) : ({ gprs := c } : Clobbers).Agree s s'' :=
  Clobbers.Agree.mono ⟨fun r hr => h r (by simpa using hr), fun v hv => by simp at hv,
    fun h => by simp at h, fun h => by simp at h⟩ (h₁.trans h₂)

theorem count_val (regs : Reg64s) (c : Nat) (hc : c < 2 ^ 32) :
    (regs.set (.low .rcx .W32) ((Int64.ofNat c).toBitVec.truncate 32)).get64 .rcx =
      BitVec.ofNat 64 c := by
  simp only [Reg64s.set, get64_set64_self, BitVec.truncate]
  apply BitVec.eq_of_toNat_eq
  simp
  omega

theorem movsPart_spec (w : Width) (c : Nat) (hc : c < 2 ^ 32) (hcw : c * w.bytes ≤ 2 ^ 64)
    [l : WellFormedLayout (movsPart w c)] (A B : BitVec 64) (cs : List UInt8)
    (hcs : cs.length = c * w.bytes) (F : Mem 64 → Prop) :
    FragmentSpec (movsPart w c)
      (fun s => s.df = false ∧ s.regs.get64 .rsi = A ∧ s.regs.get64 .rdi = B ∧
        (s.dmem =⋆ Eq (cs.At A) ⋆ Owned (c * w.bytes) B ⋆ F))
      (fun s s' => (s'.dmem =⋆ Eq (cs.At A) ⋆ Eq (cs.At B) ⋆ F) ∧
        s'.regs.get64 .rsi = A + .ofNat 64 (c * w.bytes) ∧
        s'.regs.get64 .rdi = B + .ofNat 64 (c * w.bytes) ∧
        ({ gprs := [.rsi, .rdi, .rcx] } : Clobbers).Agree s s') := by
  by_cases h0 : c = 0
  · subst h0
    have hp : movsPart w 0 = [] := rfl
    rw [Nat.zero_mul, List.length_eq_zero_iff] at hcs
    subst hcs
    revert l; rw [hp]; intro l
    refine FragmentSpec.weaken (M := X86Asm.machine) (FragmentSpec.nil (M := X86Asm.machine) (l := l) _) (fun _ h => h) ?_
    rintro s s' ⟨-, hA, hB, hm⟩ rfl
    refine ⟨?_, by simp [hA], by simp [hB], Clobbers.Agree.refl _ _⟩
    rw [Nat.zero_mul, Owned.zero] at hm
    simp only [eq_nil_At] at hm ⊢
    exact hm
  · have hp : movsPart w c = [countInstr c, repMovs w] := by simp [movsPart, h0]
    revert l; rw [hp]; intro l
    rintro s ⟨hdf, hA, hB, hm⟩
    change Eventually (step1 _) _ ⟨s, (_ : _root_.Program).toExecutable.startAddr⟩
    rw [← Kraken.Executable.addrOf_zero]
    refine step_at (k := 0) (d := .instr (.regular .W64 .W32
      (.mov (.reg (.low .rcx .W32)) (.imm (.int64 (Int64.ofNat c)))) false)) rfl ?_
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
      Operand.interp, MachineData.set, MachineData.setReg, ConstExpr.interp!]
    refine step_at (k := 1) (d := .instr (.regular .W64 w (.movs true) false)) rfl ?_
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp, hdf,
      MachineData.repString, Bool.false_eq_true, ↓reduceIte, get_low64, count_val _ c hc,
      BitVec.toNat_ofNat, show (Width.W64 == Width.W32) = false from rfl, Bool.and_false,
      Nat.mod_eq_of_lt (show c < 2 ^ Width.W64.bits by simp; omega)]
    refine repeat_movs w _ _ c _ A B cs F (by rw [get64_set_ne _ _ (by decide)]; exact hA)
      (by rw [get64_set_ne _ _ (by decide)]; exact hB) hcs hcw hm ?_
    intro s' hm' hA' hB' _ hag
    refine .done _ ⟨rfl, hm', hA', hB', agree_trans_gprs (a := [.rcx]) (b := [.rsi, .rdi, .rcx])
      (s' := ⟨s.regs.set (.low .rcx .W32) (BitVec.truncate 32 (Int64.ofNat c).toBitVec), s.zmms,
        s.status, false, s.fsBase, s.gsBase, s.dmem⟩)
      (agree_gprs (fun r hr => get64_set_ne _ _ (fun h => hr (List.mem_singleton.mpr h)))
        rfl rfl hdf.symm rfl rfl) hag (fun r h => by cases r <;> simp at h ⊢)⟩

def stosStep [AddressSize] (w : Width) (s : MachineData) (next : MachineData → Effects) : Effects :=
  s.store (s.stringPtr .rdi) (s.regs.get (.low .rax w)) fun s => next (s.stepString .rdi w.bytes)

theorem stos_regs (s : MachineData) (d : Int) :
    let t := @MachineData.stepString ⟨.W64⟩ (@MachineData.stepString ⟨.W64⟩ s .rdi d) .rcx (-1)
    t.regs.get64 .rdi = s.regs.get64 .rdi + BitVec.ofInt 64 d ∧
    t.regs.get64 .rcx = s.regs.get64 .rcx + BitVec.ofInt 64 (-1) ∧
    ({ gprs := [.rdi, .rcx] } : Clobbers).Agree s t ∧ t.dmem = s.dmem := by
  simp only [stepString64]
  refine ⟨rfl, rfl, agree_gprs (fun r hr => ?_) rfl rfl rfl rfl rfl, by first | rfl | trivial⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [get64_set64_ne _ _ hr.1, get64_set64_ne _ _ hr.2]

theorem repeat_stos (w : Width) (b : UInt8) (next : MachineData → Effects)
    (post : MachineState → Prop) :
    ∀ (c : Nat) (s : MachineData) (B : BitVec 64) (F : Mem 64 → Prop),
    s.regs.get64 .rdi = B → s.regs.get64 .rax = rep8 b → c * w.bytes ≤ 2 ^ 64 →
    (s.dmem =⋆ Owned (c * w.bytes) B ⋆ F) →
    (∀ s', (s'.dmem =⋆ Eq ((List.replicate (c * w.bytes) b).At B) ⋆ F) →
      s'.regs.get64 .rdi = B + .ofNat 64 (c * w.bytes) →
      s'.regs.get64 .rcx = s.regs.get64 .rcx - .ofNat 64 c →
      ({ gprs := [.rdi, .rcx] } : Clobbers).Agree s s' → (next s').All post) →
    (@MachineData.repeatString ⟨.W64⟩ (@stosStep ⟨.W64⟩ w) c s next).All post
  | 0, s, B, F, hB, _, _, hm, hnext => by
    refine hnext s ?_ (by simp [hB]) (by simp) (Clobbers.Agree.refl _ _)
    rw [Nat.zero_mul, Owned.zero] at hm
    simp only [Nat.zero_mul, List.replicate_zero, eq_nil_At]
    exact hm
  | c + 1, s, B, F, hB, hr, hle, hm, hnext => by
    have hsB : Owned ((c + 1) * w.bytes) B =
        Owned w.bytes B ⋆ Owned (c * w.bytes) (B + .ofNat 64 w.bytes) := by
      rw [Nat.succ_mul, Nat.add_comm, Owned.split _ _ _ (by rw [Nat.succ_mul] at hle; omega)]
    have hsR : Eq ((List.replicate ((c + 1) * w.bytes) b).At B) =
        Eq ((List.replicate w.bytes b).At B) ⋆
          Eq ((List.replicate (c * w.bytes) b).At (B + .ofNat 64 w.bytes)) := by
      rw [Nat.succ_mul, Nat.add_comm, ← List.replicate_append_replicate,
        Mem.At_append_sep _ _ _ (by
          rw [List.length_replicate, List.length_replicate]; rw [Nat.succ_mul] at hle; omega),
        List.length_replicate]
    rw [hsB, sep_assoc] at hm
    simp only [MachineData.repeatString, stosStep, stringPtr64, hB, get_low, hr]
    obtain ⟨bs, hbs, hm3⟩ := Owned.elim hm
    rw [store_sep s _ w _ _ bs _ hm3 hbs, Kraken.Effects.All_require_write_access]
    have hst := Mem.storeInt_sep _ w.bytes bs _ _ ⟨hm3, hbs⟩ ((rep8 b).extractLsb' 0 w.bits).toInt
    rw [fill_bytes] at hst
    obtain ⟨r2, r3, ag, dm⟩ := stos_regs { s with dmem := (Mem.storeInt s.dmem B w.bytes
      ((rep8 b).extractLsb' 0 w.bits).toInt) } w.bytes
    refine repeat_stos w b next post c _ (B + .ofNat 64 w.bytes)
      (Eq ((List.replicate w.bytes b).At B) ⋆ F)
      (by rw [r2]; simp [hB]) (by rw [ag.1 _ (by simp)]; exact hr)
      (by rw [Nat.succ_mul] at hle; omega) (by rw [dm]; sep_ac hst) ?_
    intro s' hm' hB' hC' hag'
    refine hnext s' ?_ ?_ ?_ ?_
    · rw [hsR]; sep_ac hm'
    · rw [hB', add_ofNat_add, Nat.succ_mul, Nat.add_comm]
    · rw [hC', r3, rcx_step]
    · exact agree_union_self (ag.trans hag')

theorem stosPart_spec (w : Width) (c : Nat) (hc : c < 2 ^ 32) (hcw : c * w.bytes ≤ 2 ^ 64)
    [l : WellFormedLayout (stosPart w c)] (B : BitVec 64) (b : UInt8) (F : Mem 64 → Prop) :
    FragmentSpec (stosPart w c)
      (fun s => s.df = false ∧ s.regs.get64 .rdi = B ∧ s.regs.get64 .rax = rep8 b ∧
        (s.dmem =⋆ Owned (c * w.bytes) B ⋆ F))
      (fun s s' => (s'.dmem =⋆ Eq ((List.replicate (c * w.bytes) b).At B) ⋆ F) ∧
        s'.regs.get64 .rdi = B + .ofNat 64 (c * w.bytes) ∧
        ({ gprs := [.rdi, .rcx] } : Clobbers).Agree s s') := by
  by_cases h0 : c = 0
  · subst h0
    have hp : stosPart w 0 = [] := rfl
    revert l; rw [hp]; intro l
    refine FragmentSpec.weaken (M := X86Asm.machine) (FragmentSpec.nil (M := X86Asm.machine) (l := l) _) (fun _ h => h) ?_
    rintro s s' ⟨-, hB, -, hm⟩ rfl
    refine ⟨?_, by simp [hB], Clobbers.Agree.refl _ _⟩
    rw [Nat.zero_mul, Owned.zero] at hm
    simp only [Nat.zero_mul, List.replicate_zero, eq_nil_At]
    exact hm
  · have hp : stosPart w c = [countInstr c, repStos w] := by simp [stosPart, h0]
    revert l; rw [hp]; intro l
    rintro s ⟨hdf, hB, hr, hm⟩
    change Eventually (step1 _) _ ⟨s, (_ : _root_.Program).toExecutable.startAddr⟩
    rw [← Kraken.Executable.addrOf_zero]
    refine step_at (k := 0) (d := .instr (.regular .W64 .W32
      (.mov (.reg (.low .rcx .W32)) (.imm (.int64 (Int64.ofNat c)))) false)) rfl ?_
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
      Operand.interp, MachineData.set, MachineData.setReg, ConstExpr.interp!]
    refine step_at (k := 1) (d := .instr (.regular .W64 w (.stos true) false)) rfl ?_
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp, hdf,
      MachineData.repString, Bool.false_eq_true, ↓reduceIte, get_low64, count_val _ c hc,
      BitVec.toNat_ofNat, show (Width.W64 == Width.W32) = false from rfl, Bool.and_false,
      Nat.mod_eq_of_lt (show c < 2 ^ Width.W64.bits by simp; omega)]
    refine repeat_stos w b _ _ c _ B F (by rw [get64_set_ne _ _ (by decide)]; exact hB)
      (by rw [get64_set_ne _ _ (by decide)]; exact hr) hcw hm ?_
    intro s' hm' hB' _ hag
    refine .done _ ⟨rfl, hm', hB', agree_trans_gprs (a := [.rcx]) (b := [.rdi, .rcx])
      (s' := ⟨s.regs.set (.low .rcx .W32) (BitVec.truncate 32 (Int64.ofNat c).toBitVec), s.zmms,
        s.status, false, s.fsBase, s.gsBase, s.dmem⟩)
      (agree_gprs (fun r hr => get64_set_ne _ _ (fun h => hr (List.mem_singleton.mpr h)))
        rfl rfl hdf.symm rfl rfl) hag (fun r h => by cases r <;> simp at h ⊢)⟩

/-- `leaq disp(%a), %t`. -/
theorem lea_spec (a : Addr) (t : Reg64) [l : WellFormedLayout [leaInstr a t]] :
    FragmentSpec [leaInstr a t] (fun _ => True)
      (fun s s' => s'.regs.get64 t = a.val s ∧ s'.dmem = s.dmem ∧
        ({ gprs := [t] } : Clobbers).Agree s s') := by
  intro s _
  change Eventually (step1 _) _ ⟨s, (_ : _root_.Program).toExecutable.startAddr⟩
  rw [← Kraken.Executable.addrOf_zero]
  refine step_at (k := 0) (d := .instr (.regular .W64 .W64 (.lea (.low t .W64) (a.at 0)) false))
    rfl ?_
  simp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
    MachineData.setReg]
  refine .done _ ⟨rfl, ?_, rfl, agree_gprs (fun r hr => ?_) rfl rfl rfl rfl rfl⟩
  · simp only [Reg64s.set, get64_set64_self, interp_at]
    simp
  · exact get64_set_ne _ _ (fun h => hr (List.mem_singleton.mpr h))

theorem usedLabels_leaPart (a : Addr) (t : Reg64) : (leaPart a t).usedLabels = [] := by
  unfold leaPart; split <;> rfl

/-- `leaPart a t` points `%t` at `a` (if `a` is `0(%t)` it is empty: `%t` already does). -/
theorem leaPart_spec (a : Addr) (t : Reg64) [l : WellFormedLayout (leaPart a t)] :
    FragmentSpec (leaPart a t) (fun _ => True)
      (fun s s' => s'.regs.get64 t = a.val s ∧ s'.dmem = s.dmem ∧
        ({ gprs := [t] } : Clobbers).Agree s s') := by
  by_cases h : a.base = t ∧ a.disp = 0
  · have hp : leaPart a t = [] := by simp [leaPart, h]
    revert l; rw [hp]; intro l
    refine FragmentSpec.weaken (M := X86Asm.machine) (FragmentSpec.nil (M := X86Asm.machine) (l := l) _) (fun _ h => h) ?_
    rintro s s' - rfl
    refine ⟨?_, rfl, Clobbers.Agree.refl _ _⟩
    simp [Addr.val, h.1, h.2]
  · have hp : leaPart a t = [leaInstr a t] := by simp [leaPart, h]
    revert l; rw [hp]; intro l
    exact lea_spec a t

theorem usedLabels_movsPart (w : Width) (c : Nat) : (movsPart w c).usedLabels = [] := by
  unfold movsPart; split <;> rfl

theorem usedLabels_stosPart (w : Width) (c : Nat) : (stosPart w c).usedLabels = [] := by
  unfold stosPart; split <;> rfl

theorem usedLabels_fillPart (f : Fill) (t : Reg64) : (fillPart f t).usedLabels = [] := by
  unfold fillPart; split
  · rfl
  · split <;> rfl

/-- The fill pattern for byte `b` is available: the immediate is `b`, or the register holds
`rep8 b`. -/
def Fill.Holds (f : Fill) (b : UInt8) (s : MachineData) : Prop :=
  match f with
  | .imm b' => b' = b
  | .reg r => s.regs.get64 r = rep8 b

/-- `fillPart f t` puts the fill pattern `rep8 b` in `%t`. -/
theorem fillPart_spec (f : Fill) (t : Reg64) (b : UInt8) [l : WellFormedLayout (fillPart f t)] :
    FragmentSpec (fillPart f t)
      (fun s => Fill.Holds f b s)
      (fun s s' => s'.regs.get64 t = rep8 b ∧ s'.dmem = s.dmem ∧
        ({ gprs := [t] } : Clobbers).Agree s s') := by
  cases f with
  | imm b' =>
    refine FragmentSpec.weaken (M := X86Asm.machine) (movImm_spec (Int64.ofBitVec (rep8 b')) t (l := l))
      (fun _ _ => trivial) ?_
    rintro s s' rfl ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3⟩
  | reg r =>
    by_cases h : r = t
    · subst h
      have hp : fillPart (.reg r) r = [] := by simp [fillPart]
      revert l; rw [hp]; intro l
      refine FragmentSpec.weaken (M := X86Asm.machine) (FragmentSpec.nil (M := X86Asm.machine) (l := l) _) (fun _ h => h) ?_
      rintro s s' hr rfl
      exact ⟨hr, rfl, Clobbers.Agree.refl _ _⟩
    · have hp : fillPart (.reg r) t = [movReg r t] := by simp [fillPart, h]
      revert l; rw [hp]; intro l
      refine FragmentSpec.weaken (M := X86Asm.machine) (movReg_spec r t) (fun _ _ => trivial) ?_
      rintro s s' hr ⟨h1, h2, h3⟩
      exact ⟨h1.trans hr, h2, h3⟩

/-! ## The rep forms, composed -/

/-- `rep movsq` for the multiple of 8, then `rep movsb` for the rest. -/
theorem movsBoth_spec (n : Nat) (hn : n < 2 ^ 32)
    [l : WellFormedLayout (movsPart .W64 (n / 8) ++ movsPart .W8 (n % 8))] (A B : BitVec 64)
    (bs : List UInt8) (hbs : bs.length = n) (F : Mem 64 → Prop) :
    FragmentSpec (movsPart .W64 (n / 8) ++ movsPart .W8 (n % 8))
      (fun s => s.df = false ∧ s.regs.get64 .rsi = A ∧ s.regs.get64 .rdi = B ∧
        (s.dmem =⋆ Eq (bs.At A) ⋆ Owned n B ⋆ F))
      (fun s s' => (s'.dmem =⋆ Eq (bs.At A) ⋆ Eq (bs.At B) ⋆ F) ∧
        ({ gprs := [.rsi, .rdi, .rcx] } : Clobbers).Agree s s') := by
  have hq : n / 8 * 8 ≤ bs.length := by rw [hbs]; omega
  have hsA := At_split bs (n / 8 * 8) A hq (by omega)
  have hsA' := At_split bs (n / 8 * 8) B hq (by omega)
  have hsB : Owned n B = Owned (n / 8 * 8) B ⋆ Owned (n % 8) (B + .ofNat 64 (n / 8 * 8)) := by
    conv => lhs; rw [show n = n / 8 * 8 + n % 8 by omega]
    rw [Owned.split _ _ _ (by omega)]
  have hc1 : (bs.take (n / 8 * 8)).length = n / 8 * Width.W64.bytes := by
    rw [List.length_take, Nat.min_eq_left hq]
  have hc2 : (bs.drop (n / 8 * 8)).length = n % 8 * Width.W8.bytes := by
    rw [List.length_drop, hbs]; simp; omega
  have h1 := movsPart_spec .W64 (n / 8) (by omega) (by simp; omega) (l := layoutLeft l) A B
    (bs.take (n / 8 * 8)) hc1
    (Eq ((bs.drop (n / 8 * 8)).At (A + .ofNat 64 (n / 8 * 8))) ⋆
      Owned (n % 8) (B + .ofNat 64 (n / 8 * 8)) ⋆ F)
  refine FragmentSpec.seq (M := X86Asm.machine) (closed_nil (usedLabels_movsPart _ _))
    (closed_nil (usedLabels_movsPart _ _))
    (@FragmentSpec.weaken X86Asm.machine _ (layoutLeft l) _ _ _ _ h1 (fun s ⟨hdf, hA, hB, hm⟩ =>
      ⟨hdf, hA, hB, by rw [hsA, hsB] at hm; sep_ac hm⟩) (fun _ _ _ h => h)) ?_
  rintro s ⟨hdf, -, -, -⟩
  have h2 := movsPart_spec .W8 (n % 8) (by omega) (by simp; omega) (l := layoutRight l)
    (A + .ofNat 64 (n / 8 * 8)) (B + .ofNat 64 (n / 8 * 8)) (bs.drop (n / 8 * 8)) hc2
    (Eq ((bs.take (n / 8 * 8)).At A) ⋆ Eq ((bs.take (n / 8 * 8)).At B) ⋆ F)
  refine @FragmentSpec.weaken X86Asm.machine _ (layoutRight l) _ _ _ _ h2 ?_ ?_
  · rintro s' ⟨hm', hA', hB', hag⟩
    refine ⟨(hag.2.2.2.1 rfl).trans hdf, hA', hB', ?_⟩
    simp only [Width.bytes, Nat.mul_one]
    sep_ac hm'
  · rintro s' s'' ⟨-, -, -, hag⟩ ⟨hm'', -, -, hag'⟩
    refine ⟨?_, agree_union_self (hag.trans hag')⟩
    rw [hsA, hsA']
    sep_ac hm''

theorem stosBoth_spec (n : Nat) (hn : n < 2 ^ 32)
    [l : WellFormedLayout (stosPart .W64 (n / 8) ++ stosPart .W8 (n % 8))] (B : BitVec 64)
    (b : UInt8) (F : Mem 64 → Prop) :
    FragmentSpec (stosPart .W64 (n / 8) ++ stosPart .W8 (n % 8))
      (fun s => s.df = false ∧ s.regs.get64 .rdi = B ∧ s.regs.get64 .rax = rep8 b ∧
        (s.dmem =⋆ Owned n B ⋆ F))
      (fun s s' => (s'.dmem =⋆ Eq ((List.replicate n b).At B) ⋆ F) ∧
        ({ gprs := [.rdi, .rcx] } : Clobbers).Agree s s') := by
  have hsB : Owned n B = Owned (n / 8 * 8) B ⋆ Owned (n % 8) (B + .ofNat 64 (n / 8 * 8)) := by
    conv => lhs; rw [show n = n / 8 * 8 + n % 8 by omega]
    rw [Owned.split _ _ _ (by omega)]
  have hsR : Eq ((List.replicate n b).At B) = Eq ((List.replicate (n / 8 * 8) b).At B) ⋆
      Eq ((List.replicate (n % 8) b).At (B + .ofNat 64 (n / 8 * 8))) := by
    conv => lhs; rw [show n = n / 8 * 8 + n % 8 by omega]
    rw [← List.replicate_append_replicate, Mem.At_append_sep _ _ _ (by simp; omega),
      List.length_replicate]
  have h1 := stosPart_spec .W64 (n / 8) (by omega) (by simp; omega) (l := layoutLeft l) B b
    (Owned (n % 8) (B + .ofNat 64 (n / 8 * 8)) ⋆ F)
  refine FragmentSpec.seq (M := X86Asm.machine) (closed_nil (usedLabels_stosPart _ _))
    (closed_nil (usedLabels_stosPart _ _))
    (@FragmentSpec.weaken X86Asm.machine _ (layoutLeft l) _ _ _ _ h1 (fun s ⟨hdf, hB, hr, hm⟩ =>
      ⟨hdf, hB, hr, by rw [hsB] at hm; sep_ac hm⟩) (fun _ _ _ h => h)) ?_
  rintro s ⟨hdf, -, hr, -⟩
  have h2 := stosPart_spec .W8 (n % 8) (by omega) (by simp; omega) (l := layoutRight l)
    (B + .ofNat 64 (n / 8 * 8)) b (Eq ((List.replicate (n / 8 * 8) b).At B) ⋆ F)
  refine @FragmentSpec.weaken X86Asm.machine _ (layoutRight l) _ _ _ _ h2 ?_ ?_
  · rintro s' ⟨hm', hB', hag⟩
    refine ⟨(hag.2.2.2.1 rfl).trans hdf, hB', (hag.1 .rax (by simp)).trans hr, ?_⟩
    simp only [Width.bytes, Nat.mul_one]
    sep_ac hm'
  · rintro s' s'' ⟨-, -, hag⟩ ⟨hm'', -, hag'⟩
    refine ⟨?_, agree_union_self (hag.trans hag')⟩
    rw [hsR]
    simp only [Width.bytes, Nat.mul_one] at hm''
    sep_ac hm''

theorem copyLeas_spec (src dst : Addr)
    (halias : ¬(src.base = .rsi ∧ src.disp = 0) → dst.base ≠ .rsi)
    [l : WellFormedLayout (leaPart src .rsi ++ leaPart dst .rdi)] :
    FragmentSpec (leaPart src .rsi ++ leaPart dst .rdi) (fun _ => True)
      (fun s s' => s'.regs.get64 .rsi = src.val s ∧ s'.regs.get64 .rdi = dst.val s ∧
        s'.dmem = s.dmem ∧ ({ gprs := [.rsi, .rdi] } : Clobbers).Agree s s') := by
  refine FragmentSpec.seq (M := X86Asm.machine) (closed_nil (usedLabels_leaPart _ _))
    (closed_nil (usedLabels_leaPart _ _)) (leaPart_spec src .rsi (l := layoutLeft l)) ?_
  intro s _
  refine FragmentSpec.weaken (M := X86Asm.machine) (leaPart_spec dst .rdi (l := layoutRight l)) (fun _ _ => trivial) ?_
  rintro s1 s2 ⟨h1, hm1, ag1⟩ ⟨h2, hm2, ag2⟩
  have hd : dst.val s1 = dst.val s := by
    by_cases hb : dst.base = .rsi
    · have hs : src.base = .rsi ∧ src.disp = 0 := Classical.byContradiction fun h => halias h hb
      rw [Addr.val, Addr.val, hb, h1]
      simp [Addr.val, hs.1, hs.2]
    · simp only [Addr.val, ag1.1 dst.base (by simpa using hb)]
  refine ⟨(ag2.1 .rsi (by simp)).trans h1, h2.trans hd, hm2.trans hm1,
    agree_trans_gprs ag1 ag2 (fun r h => by cases r <;> simp at h ⊢)⟩

theorem setLeas_spec (dst : Addr) (f : Fill) (b : UInt8)
    (halias : ∀ r, f = .reg r → ¬(dst.base = .rdi ∧ dst.disp = 0) → r ≠ .rdi)
    [l : WellFormedLayout (leaPart dst .rdi ++ fillPart f .rax)] :
    FragmentSpec (leaPart dst .rdi ++ fillPart f .rax)
      (fun s => f.Holds b s)
      (fun s s' => s'.regs.get64 .rdi = dst.val s ∧ s'.regs.get64 .rax = rep8 b ∧
        s'.dmem = s.dmem ∧ ({ gprs := [.rdi, .rax] } : Clobbers).Agree s s') := by
  refine FragmentSpec.seq (M := X86Asm.machine) (closed_nil (usedLabels_leaPart _ _))
    (closed_nil (usedLabels_fillPart _ _))
    (@FragmentSpec.weaken X86Asm.machine _ (layoutLeft l) _ _ _ _ (leaPart_spec dst .rdi (l := layoutLeft l))
      (fun _ _ => trivial) (fun _ _ _ h => h)) ?_
  intro s hf
  refine FragmentSpec.weaken (M := X86Asm.machine) (fillPart_spec f .rax b (l := layoutRight l)) ?_ ?_
  · rintro s1 ⟨h1, -, ag1⟩
    cases f with
    | imm b' => exact hf
    | reg r =>
      show s1.regs.get64 r = rep8 b
      change s.regs.get64 r = rep8 b at hf
      by_cases hr : r = .rdi
      · subst hr
        have hs : dst.base = .rdi ∧ dst.disp = 0 :=
          Classical.byContradiction fun h => halias _ rfl h rfl
        rw [h1]; simp only [Addr.val, hs.1, hs.2]; simpa using hf
      · rw [ag1.1 r (by simpa using hr)]; exact hf
  · rintro s1 s2 ⟨h1, hm1, ag1⟩ ⟨h2, hm2, ag2⟩
    exact ⟨(ag2.1 .rdi (by simp)).trans h1, h2, hm2.trans hm1,
      agree_trans_gprs ag1 ag2 (fun r h => by cases r <;> simp at h ⊢)⟩

theorem repCopyProg_eq (src dst : Addr) (n : Nat) :
    repCopyProg src dst n = (leaPart src .rsi ++ leaPart dst .rdi) ++
      (movsPart .W64 (n / 8) ++ movsPart .W8 (n % 8)) := by
  simp [repCopyProg]

theorem repSetProg_eq (dst : Addr) (f : Fill) (n : Nat) :
    repSetProg dst f n = (leaPart dst .rdi ++ fillPart f .rax) ++
      (stosPart .W64 (n / 8) ++ stosPart .W8 (n % 8)) := by
  simp [repSetProg]

/-- **The rep copy.** -/
theorem repCopy_spec (src dst : Addr) (n : Nat) (hn : n < 2 ^ 32)
    (halias : ¬(src.base = .rsi ∧ src.disp = 0) → dst.base ≠ .rsi)
    (bs : List UInt8) (hbs : bs.length = n) (R : Mem 64 → Prop) :
    ∀ [WellFormedLayout (repCopyProg src dst n)],
    FragmentSpec (repCopyProg src dst n)
      (fun s => s.df = false ∧ (s.dmem =⋆ Eq (bs.At (src.val s)) ⋆ Owned n (dst.val s) ⋆ R))
      (fun s s' => (s'.dmem =⋆ Eq (bs.At (src.val s)) ⋆ Eq (bs.At (dst.val s)) ⋆ R) ∧
        ({ gprs := [.rsi, .rdi, .rcx] } : Clobbers).Agree s s') := by
  intro l
  revert l; rw [repCopyProg_eq]; intro l
  refine FragmentSpec.seq (M := X86Asm.machine)
    (closed_nil (by rw [usedLabels_append', usedLabels_leaPart, usedLabels_leaPart]; rfl))
    (closed_nil (by rw [usedLabels_append', usedLabels_movsPart, usedLabels_movsPart]; rfl))
    (@FragmentSpec.weaken X86Asm.machine _ (layoutLeft l) _ _ _ _ (copyLeas_spec src dst halias (l := layoutLeft l))
      (fun _ _ => trivial) (fun _ _ _ h => h)) ?_
  rintro s ⟨hdf, hm⟩
  refine FragmentSpec.weaken (M := X86Asm.machine)
    (movsBoth_spec n hn (l := layoutRight l) (src.val s) (dst.val s) bs hbs R) ?_ ?_
  · rintro s1 ⟨h1, h2, hm1, ag⟩
    exact ⟨(ag.2.2.2.1 rfl).trans hdf, h1, h2, by rw [hm1]; exact hm⟩
  · rintro s1 s2 ⟨-, -, -, ag⟩ ⟨hm2, ag'⟩
    exact ⟨hm2, agree_trans_gprs ag ag' (fun r h => by cases r <;> simp at h ⊢)⟩

/-- **The rep set.** -/
theorem repSet_spec (dst : Addr) (f : Fill) (n : Nat) (hn : n < 2 ^ 32)
    (halias : ∀ r, f = .reg r → ¬(dst.base = .rdi ∧ dst.disp = 0) → r ≠ .rdi)
    (b : UInt8) (R : Mem 64 → Prop) :
    ∀ [WellFormedLayout (repSetProg dst f n)],
    FragmentSpec (repSetProg dst f n)
      (fun s => s.df = false ∧
        f.Holds b s ∧
        (s.dmem =⋆ Owned n (dst.val s) ⋆ R))
      (fun s s' => (s'.dmem =⋆ Eq ((List.replicate n b).At (dst.val s)) ⋆ R) ∧
        ({ gprs := [.rdi, .rcx, .rax] } : Clobbers).Agree s s') := by
  intro l
  revert l; rw [repSetProg_eq]; intro l
  refine FragmentSpec.seq (M := X86Asm.machine)
    (closed_nil (by rw [usedLabels_append', usedLabels_leaPart, usedLabels_fillPart]; rfl))
    (closed_nil (by rw [usedLabels_append', usedLabels_stosPart, usedLabels_stosPart]; rfl))
    (@FragmentSpec.weaken X86Asm.machine _ (layoutLeft l) _ _ _ _ (setLeas_spec dst f b halias (l := layoutLeft l))
      (fun _ ⟨_, hf, _⟩ => hf) (fun _ _ _ h => h)) ?_
  rintro s ⟨hdf, -, hm⟩
  refine FragmentSpec.weaken (M := X86Asm.machine) (stosBoth_spec n hn (l := layoutRight l) (dst.val s) b R) ?_ ?_
  · rintro s1 ⟨h1, h2, hm1, ag⟩
    exact ⟨(ag.2.2.2.1 rfl).trans hdf, h1, h2, by rw [hm1]; exact hm⟩
  · rintro s1 s2 ⟨-, -, -, ag⟩ ⟨hm2, ag'⟩
    exact ⟨hm2, agree_trans_gprs ag ag' (fun r h => by cases r <;> simp at h ⊢)⟩

/-! ## The unrolled forms, from offset 0 -/

/-- **The unrolled copy** of a tiling of `[0, n)`. -/
theorem unrolledCopy_spec (src dst : Addr) (sc : Reg64) (hs : sc ≠ src.base)
    (hd : sc ≠ dst.base) (ms : List (Nat × Width)) (n : Nat) (ht : Tiles 0 ms n)
    (hn : n ≤ 2 ^ 64) (bs : List UInt8) (hbs : bs.length = n) (R : Mem 64 → Prop)
    [l : WellFormedLayout (copyProg src dst sc ms)] :
    FragmentSpec (copyProg src dst sc ms)
      (fun s => s.dmem =⋆ Eq (bs.At (src.val s)) ⋆ Owned n (dst.val s) ⋆ R)
      (fun s s' => (s'.dmem =⋆ Eq (bs.At (src.val s)) ⋆ Eq (bs.At (dst.val s)) ⋆ R) ∧
        ({ gprs := [sc] } : Clobbers).Agree s s') := by
  intro s hm
  have h := copyProg_spec src dst sc hs hd ms 0 n ht hn (src.val s) (dst.val s) bs
    (by rw [hbs]; rfl) R s ⟨rfl, rfl, by simpa using hm⟩
  refine eventually_weaken _ _ _ _ ?_ h
  rintro st ⟨hpc, hm', ag⟩
  exact ⟨hpc, by simpa using hm', ag⟩

/-- **The unrolled set** of a tiling of `[0, n)`. -/
theorem unrolledSet_spec (dst : Addr) (f : Fill) (sc : Reg64)
    (hd : ∀ b', f = .imm b' → sc ≠ dst.base)
    (ms : List (Nat × Width)) (n : Nat) (ht : Tiles 0 ms n) (hn : n ≤ 2 ^ 64) (b : UInt8)
    (R : Mem 64 → Prop) [l : WellFormedLayout (unrolledSetProg dst f sc ms)] :
    FragmentSpec (unrolledSetProg dst f sc ms)
      (fun s => f.Holds b s ∧ (s.dmem =⋆ Owned n (dst.val s) ⋆ R))
      (fun s s' => (s'.dmem =⋆ Eq ((List.replicate n b).At (dst.val s)) ⋆ R) ∧
        (f.unrolledClobbers sc).Agree s s') := by
  by_cases h0 : ms = []
  · subst h0
    simp only [Tiles] at ht
    subst ht
    have hp : unrolledSetProg dst f sc [] = [] := by simp [unrolledSetProg]
    revert l; rw [hp]; intro l
    refine FragmentSpec.weaken (M := X86Asm.machine) (FragmentSpec.nil (M := X86Asm.machine) (l := l) _) (fun _ h => h) ?_
    rintro s s' ⟨-, hm⟩ rfl
    refine ⟨?_, Clobbers.Agree.refl _ _⟩
    rw [Owned.zero] at hm
    simp only [List.replicate_zero, eq_nil_At]
    exact hm
  · cases f with
    | imm b' =>
      have hp : unrolledSetProg dst (.imm b') sc ms = fillPart (.imm b') sc ++ setProg sc dst ms :=
        by simp [unrolledSetProg, h0, Fill.srcReg]
      revert l; rw [hp]; intro l
      refine FragmentSpec.seq (M := X86Asm.machine) (closed_nil (usedLabels_fillPart _ _))
        (closed_nil (usedLabels_setProg _ _ _))
        (@FragmentSpec.weaken X86Asm.machine _ (layoutLeft l) _ _ _ _ (fillPart_spec (.imm b') sc b
          (l := layoutLeft l)) (fun _ h => h.1) (fun _ _ _ h => h)) ?_
      rintro s ⟨-, hm⟩
      refine FragmentSpec.weaken (M := X86Asm.machine) (@setProg_spec sc dst ms 0 n ht hn (dst.val s) b R
        (layoutRight l)) ?_ ?_
      · rintro s1 ⟨h1, hm1, ag⟩
        refine ⟨?_, h1, ?_⟩
        · simp only [Addr.val, ag.1 dst.base (fun h => hd b' rfl (List.mem_singleton.mp h).symm)]
        · rw [hm1]; simpa using hm
      · rintro s1 s2 ⟨-, -, ag⟩ ⟨hm2, ag'⟩
        refine ⟨by simpa using hm2, agree_trans_gprs (b := []) ag ⟨ag'.1, ag'.2⟩
          (fun r h => by simp at h ⊢; exact h)⟩
    | reg r =>
      have hp : unrolledSetProg dst (.reg r) sc ms = setProg r dst ms :=
        by simp [unrolledSetProg, h0, Fill.srcReg]
      revert l; rw [hp]; intro l
      intro s ⟨hr, hm⟩
      refine eventually_weaken _ _ _ _ ?_
        (setProg_spec r dst ms 0 n ht hn (dst.val s) b R s ⟨rfl, hr, by simpa using hm⟩)
      rintro st ⟨hpc, hm', ag⟩
      exact ⟨hpc, by simpa using hm', ag⟩

/-! ## The checks -/

theorem CopyArgs.ok_n {a : CopyArgs} (h : a.ok = true) : a.n < 2 ^ 31 := by
  simp [CopyArgs.ok, CopyArgs.errors] at h
  exact h.2.1

theorem CopyArgs.ok_rep {a : CopyArgs} (h : a.ok = true) (hr : a.useRep = true) :
    ¬(a.src.base = .rsi ∧ a.src.disp = 0) → a.dst.base ≠ .rsi := by
  intro hs hd
  simp [CopyArgs.ok, CopyArgs.errors, hr, CopyArgs.srcLea, hd] at h
  exact hs h.2.2.2.2

theorem CopyArgs.ok_unrolled {a : CopyArgs} (h : a.ok = true) (hr : a.useRep = false) :
    a.scratch ≠ a.src.base ∧ a.scratch ≠ a.dst.base := by
  simp [CopyArgs.ok, CopyArgs.errors, hr] at h
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- An accepted unrolled copy is at most `maxUnrolled` bytes. -/
theorem CopyArgs.ok_unrolled_le {a : CopyArgs} (h : a.ok = true) (hr : a.useRep = false) :
    a.n ≤ maxUnrolled := by
  simp [CopyArgs.ok, CopyArgs.errors, hr] at h
  exact h.2.2.2.2.2.2.2

theorem SetArgs.ok_n {a : SetArgs} (h : a.ok = true) : a.n < 2 ^ 31 := by
  simp [SetArgs.ok, SetArgs.errors] at h
  exact h.2.1

theorem SetArgs.ok_rep {a : SetArgs} (h : a.ok = true) (hr : a.useRep = true) :
    ∀ r, a.fill = .reg r → ¬(a.dst.base = .rdi ∧ a.dst.disp = 0) → r ≠ .rdi := by
  intro r hf hs hd
  simp [SetArgs.ok, SetArgs.errors, hr, hf, SetArgs.dstLea, hd] at h
  exact hs h.2.2.2

theorem SetArgs.ok_unrolled {a : SetArgs} (h : a.ok = true) (hr : a.useRep = false) (b : UInt8)
    (hf : a.fill = .imm b) : a.scratch ≠ a.dst.base := by
  simp [SetArgs.ok, SetArgs.errors, hr, hf] at h
  exact h.2.2.2.2.1

/-- An accepted unrolled set is at most `maxUnrolled` bytes. -/
theorem SetArgs.ok_unrolled_le {a : SetArgs} (h : a.ok = true) (hr : a.useRep = false) :
    a.n ≤ maxUnrolled := by
  cases hf : a.fill <;> simp [SetArgs.ok, SetArgs.errors, hr, hf] at h
  · exact h.2.2.2.2.2
  · exact h.2.2.2

/-! ## `Verified` fragments -/

/-- The ghost values of a copy: the source bytes and the rest of memory. -/
structure CopyGhost where
  bs : List UInt8
  R : Mem 64 → Prop

/-- The ghost values of a set: the fill byte and the rest of memory. -/
structure SetGhost where
  b : UInt8
  R : Mem 64 → Prop

namespace CopyArgs
variable (a : CopyArgs)

/-- The precondition: DF clear; the `n` source bytes `bs` readable at `src`, the `n` bytes at
`dst` owned, and the rest of memory `R`, all disjoint. -/
def pre (g : CopyGhost) (s : MachineData) : Prop :=
  s.df = false ∧ g.bs.length = a.n ∧
    (s.dmem =⋆ Eq (g.bs.At (a.src.val s)) ⋆ Owned a.n (a.dst.val s) ⋆ g.R)

/-- The postcondition: the destination holds `bs`, the source is unchanged and the rest of
memory again satisfies `R` (the addresses are those of the initial state). `R` is preserved,
not the memory itself: instantiate `R := Eq m` for byte-for-byte preservation. -/
def post (g : CopyGhost) (s s' : MachineData) : Prop :=
  s'.dmem =⋆ Eq (g.bs.At (a.src.val s)) ⋆ Eq (g.bs.At (a.dst.val s)) ⋆ g.R

theorem usedLabels_prog : a.prog.usedLabels = [] := by
  unfold prog; split
  · rw [repCopyProg, usedLabels_append', usedLabels_append', usedLabels_append',
      usedLabels_leaPart, usedLabels_leaPart, usedLabels_movsPart, usedLabels_movsPart]; rfl
  · exact usedLabels_copyProg _ _ _ _

/-- **`Block.copy` meets its contract**, for every size, alignment and layout. -/
theorem spec (h : a.ok = true) [l : WellFormedLayout a.prog] (g : CopyGhost) :
    FragmentSpec a.prog (a.pre g) (fun s s' => a.post g s s' ∧ a.clobbers.Agree s s') := by
  have hn := ok_n h
  cases hr : a.useRep
  · have hp : a.prog = copyProg a.src a.dst a.scratch a.moveList := by simp [prog, hr]
    have hc : a.clobbers = { gprs := [a.scratch] } := by simp [clobbers, hr]
    revert l; rw [hp, hc]; intro l
    obtain ⟨hs, hd⟩ := ok_unrolled h hr
    rintro s ⟨-, hlen, hm⟩
    exact unrolledCopy_spec a.src a.dst a.scratch hs hd a.moveList a.n (moves_tiles _ _ _)
      (by omega) g.bs hlen g.R s hm
  · have hp : a.prog = repCopyProg a.src a.dst a.n := by simp [prog, hr]
    have hc : a.clobbers = { gprs := [.rsi, .rdi, .rcx] } := by simp [clobbers, hr]
    revert l; rw [hp, hc]; intro l
    rintro s ⟨hdf, hlen, hm⟩
    exact repCopy_spec a.src a.dst a.n (by omega) (ok_rep h hr) g.bs hlen g.R s ⟨hdf, hm⟩

end CopyArgs

namespace SetArgs
variable (a : SetArgs)

/-- The precondition: DF clear; the fill pattern for `b` available (`Fill.Holds`); the `n` bytes
at `dst` owned, disjoint from the rest of memory `R`. -/
def pre (g : SetGhost) (s : MachineData) : Prop :=
  s.df = false ∧ a.fill.Holds g.b s ∧ (s.dmem =⋆ Owned a.n (a.dst.val s) ⋆ g.R)

/-- The postcondition: the destination holds `n` copies of `b`, and the rest of memory again
satisfies `R` (`R` is preserved; `R := Eq m` gives byte-for-byte preservation). -/
def post (g : SetGhost) (s s' : MachineData) : Prop :=
  s'.dmem =⋆ Eq ((List.replicate a.n g.b).At (a.dst.val s)) ⋆ g.R

theorem usedLabels_prog : a.prog.usedLabels = [] := by
  unfold prog; split
  · rw [repSetProg, usedLabels_append', usedLabels_append', usedLabels_append',
      usedLabels_leaPart, usedLabels_fillPart, usedLabels_stosPart, usedLabels_stosPart]; rfl
  · unfold unrolledSetProg; split
    · rfl
    · rw [usedLabels_append', usedLabels_setProg]
      split
      · rw [usedLabels_fillPart]; rfl
      · rfl

/-- **`Block.set` meets its contract**, for every size, alignment and layout. -/
theorem spec (h : a.ok = true) [l : WellFormedLayout a.prog] (g : SetGhost) :
    FragmentSpec a.prog (a.pre g) (fun s s' => a.post g s s' ∧ a.clobbers.Agree s s') := by
  have hn := ok_n h
  cases hr : a.useRep
  · have hp : a.prog = unrolledSetProg a.dst a.fill a.scratch a.moveList := by simp [prog, hr]
    have hc : a.clobbers = a.fill.unrolledClobbers a.scratch := by simp [clobbers, hr]
    revert l; rw [hp, hc]; intro l
    rintro s ⟨-, hf, hm⟩
    exact unrolledSet_spec a.dst a.fill a.scratch (fun b' hb => ok_unrolled h hr b' hb) a.moveList
      a.n (moves_tiles _ _ _) (by omega) g.b g.R s ⟨hf, hm⟩
  · have hp : a.prog = repSetProg a.dst a.fill a.n := by simp [prog, hr]
    have hc : a.clobbers = { gprs := [.rdi, .rcx, .rax] } := by simp [clobbers, hr]
    revert l; rw [hp, hc]; intro l
    rintro s ⟨hdf, hf, hm⟩
    exact repSet_spec a.dst a.fill a.n (by omega) (ok_rep h hr) g.b g.R s ⟨hdf, hf, hm⟩

end SetArgs

/-- `Block.copy` as a `Verified` fragment. -/
def copyVerified (a : CopyArgs) (h : a.ok = true) : Verified CopyGhost where
  prog := a.prog
  clobbers := a.clobbers
  pre _ := a.pre
  post _ := a.post
  closed := closed_nil a.usedLabels_prog
  spec l g := @CopyArgs.spec a h l g

/-- `Block.set` as a `Verified` fragment. -/
def setVerified (a : SetArgs) (h : a.ok = true) : Verified SetGhost where
  prog := a.prog
  clobbers := a.clobbers
  pre _ := a.pre
  post _ := a.post
  closed := closed_nil a.usedLabels_prog
  spec l g := @SetArgs.spec a h l g

/-- **`Block.copy`**: the checked constructor. Rejects (with the reasons) requests whose
registers alias in a way the code cannot handle (see `CopyArgs.errors`). -/
def copy (a : CopyArgs) : Except String (Verified CopyGhost) :=
  if h : a.ok = true then .ok (copyVerified a h) else .error ("; ".intercalate a.errors)

/-- **`Block.set`**: the checked constructor (see `SetArgs.errors`). -/
def set (a : SetArgs) : Except String (Verified SetGhost) :=
  if h : a.ok = true then .ok (setVerified a h) else .error ("; ".intercalate a.errors)

end X86Asm.Block
