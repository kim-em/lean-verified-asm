/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

/-!
# Bytes for the object writer

Little-endian fixed-width integers, the LEB128 variable-length integers of DWARF (DWARF 5,
§7.6), padding, and NUL-terminated strings, appended to a `ByteArray`.

The LEB128 encoders come with their decoders and the round-trip theorems
`Elf.ulebDecode_uleb` and `Elf.slebDecode_sleb`: decoding an encoding gives back the value
and consumes exactly its bytes, whatever follows.
-/

@[expose] public section

namespace LeanX86Asm.Elf

/-- The low `n` bytes of `v` modulo `2 ^ (8 n)`, little-endian. -/
def le (n : Nat) (v : Int) : List UInt8 :=
  let u := (v % (2 ^ (8 * n) : Int)).toNat
  (List.range n).map fun i => (u / 2 ^ (8 * i) % 256).toUInt8

/-- Append the low `n` bytes of `v`, little-endian. -/
def _root_.ByteArray.pushLe (b : ByteArray) (n : Nat) (v : Int) : ByteArray :=
  (le n v).foldl ByteArray.push b

/-- Append a list of bytes. -/
def _root_.ByteArray.pushList (b : ByteArray) (l : List UInt8) : ByteArray :=
  l.foldl ByteArray.push b

/-- Append `n` copies of `x`. -/
def _root_.ByteArray.pushN (b : ByteArray) (n : Nat) (x : UInt8 := 0) : ByteArray :=
  n.fold (init := b) fun _ _ b => b.push x

/-- Append zero bytes up to a multiple of `a` (`a ≤ 1`: nothing). -/
def _root_.ByteArray.padTo (b : ByteArray) (a : Nat) (x : UInt8 := 0) : ByteArray :=
  if a ≤ 1 then b else b.pushN ((a - b.size % a) % a) x

/-- Append the UTF-8 bytes of `s` and a NUL. -/
def _root_.ByteArray.pushCStr (b : ByteArray) (s : String) : ByteArray :=
  (b ++ s.toUTF8).push 0

/-- `x` rounded up to a multiple of `a` (`a = 0`: `x`). -/
def alignUp (x a : Nat) : Nat := if a = 0 then x else (x + a - 1) / a * a

/-! ## LEB128 -/

/-- Unsigned LEB128: seven bits per byte, low bits first, bit 7 set on every byte but the
last. -/
def uleb (n : Nat) : List UInt8 :=
  if h : n < 128 then [n.toUInt8]
  else (n % 128 + 128).toUInt8 :: uleb (n / 128)
termination_by n
decreasing_by omega

/-- Signed LEB128: seven bits per byte, low bits first, until the rest is the sign extension
of bit 6 of the last byte. -/
def sleb (i : Int) : List UInt8 :=
  if h : -64 ≤ i ∧ i < 64 then [(i % 128).toNat.toUInt8]
  else ((i % 128).toNat + 128).toUInt8 :: sleb (i / 128)
termination_by i.natAbs
decreasing_by omega

/-- Decode an unsigned LEB128 number at the start of `bs`: the value and the remaining bytes. -/
def ulebDecode : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: rest =>
    if b.toNat < 128 then some (b.toNat, rest)
    else (ulebDecode rest).map fun (v, r) => (b.toNat - 128 + 128 * v, r)

/-- Decode a signed LEB128 number at the start of `bs`: the value and the remaining bytes. -/
def slebDecode : List UInt8 → Option (Int × List UInt8)
  | [] => none
  | b :: rest =>
    if b.toNat < 128 then
      some (if b.toNat < 64 then b.toNat else (b.toNat : Int) - 128, rest)
    else (slebDecode rest).map fun (v, r) => ((b.toNat : Int) - 128 + 128 * v, r)

theorem toNat_toUInt8 {n : Nat} (h : n < 256) : n.toUInt8.toNat = n := by
  simp [Nat.toUInt8, Nat.mod_eq_of_lt h]

theorem ulebDecode_uleb (n : Nat) (rest : List UInt8) :
    ulebDecode (uleb n ++ rest) = some (n, rest) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [uleb]
    split
    · rename_i h
      simp [ulebDecode, toNat_toUInt8 (by omega : n < 256), h]
    · rename_i h
      have h1 : (n % 128 + 128).toUInt8.toNat = n % 128 + 128 :=
        toNat_toUInt8 (by omega)
      rw [List.cons_append, ulebDecode, h1, ih (n / 128) (by omega)]
      split
      · omega
      · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
        omega

theorem slebDecode_sleb (i : Int) (rest : List UInt8) :
    slebDecode (sleb i ++ rest) = some (i, rest) := by
  induction h : i.natAbs using Nat.strongRecOn generalizing i with
  | _ n ih =>
    rw [sleb]
    split
    · rename_i hr
      have hlt : (i % 128).toNat < 256 := by omega
      rw [List.cons_append, List.nil_append, slebDecode, toNat_toUInt8 hlt]
      split
      · simp only [Option.some.injEq, Prod.mk.injEq, and_true]
        split <;> omega
      · omega
    · rename_i hr
      have hlt : (i % 128).toNat + 128 < 256 := by omega
      rw [List.cons_append, slebDecode, toNat_toUInt8 hlt,
        ih (i / 128).natAbs (by omega) (i / 128) rfl]
      split
      · omega
      · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
        omega

end LeanX86Asm.Elf
