/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Decode.Decode

/-!
# Normalisation

`normalise S pc i` is the instruction the decoder gives back for the word `encode i` resolves
to at address `pc` under the symbol map `S` (`Fragment.resolveWith S pc`: `S k l` the address,
or table entry, a fixup of kind `k` against `l` uses; for a link, `withLink L G T I D`, the
symbols at `L` and the link's GOT, TP-offset, GOT TP-offset and descriptor tables). It resolves
`i` the way the fixup does, and makes canonical every choice the encoding loses. The
encoder/decoder agreement (the inverse theorem, milestone 19, after x86-64's
`X86Asm.Decode.Inverse`) is then

  `encode i = .ok f → f.resolveWith S pc = .ok bs →
     decodeBytes bs = some (normalise S pc i)`

proved for every form the encoder accepts and every `S` (`encode_resolveWith_decode`, in
`AArch64Asm.Decode.Inverse.Main`), and tested on every encoder class (`tests/A64DecodeTests.lean`).

**Resolution.** Each symbolic field becomes the literal the resolved word holds, looked up in
`S` at the kind the encoder gives the fixup:
* a branch, `cbz`/`tbz` or `adr` target `sym + k` becomes the displacement `S + A - P`, and an
  `adrp` target (`sym + k` or `:pg_hi21:(sym + k)`) the page displacement
  `Page(S + A) - Page(P)`: the value of the fixup's relocation kind (`RelocKind.value`, in
  64-bit arithmetic);
* a `:lo12:(sym + k)` field (`add`, and a load's, store's or `prfm`'s unsigned offset) becomes
  the low 12 bits of `S + A`: the immediate of `add`, the byte offset of a load or store;
* the modifier forms likewise, with their table's entry for `S` (and no addend): an `adrp`
  target `:got:s`, `:gottprel:s` or `:tlsdesc:s` becomes `Page(S) - Page(P)` (`ADR_GOT_PAGE`,
  `TLSIE_ADR_GOTTPREL_PAGE21`, `TLSDESC_ADR_PAGE21`: `RelocKind.modPage`), and a 64-bit load's
  `:got_lo12:s`, `:gottprel_lo12:s` or `:tlsdesc_lo12:s` the low 12 bits of `S`
  (`RelocKind.modLd64`); `add`'s `:tlsdesc_lo12:s` the low 12 bits of the descriptor's address,
  and `:tprel_lo12_nc:(s + k)` and `:tprel_hi12:(s + k)` bits 11 to 0 and 23 to 12 of
  `TPREL(s) + k` (`addImm`, after the encoder's `addLo12` and `tprelOf`);
* `blr` marked `.tlsdesccall s` becomes `blr`: the marker writes nothing. The decoder needs
  nothing new: the words are an ordinary `adrp`, `ldr`, `add` and `blr`.

**What the encoding loses**, each made canonical here (the decoder produces the canonical
choice):
1. *Constant expressions.* A field taking a constant (`constOf`: immediates, offsets, logical
   and move-wide immediates) takes any expression of literals, folded in 64-bit arithmetic: it
   becomes the literal it folds to (`1 + 2` is `3`). A literal target (`.int64 k`) is kept.
2. *The width of `nop`.* `NOP {w}` is one word at either width: the normal form is 64-bit.
3. *`tbz`/`tbnz` of an X register below bit 32.* The word's `b5` is the bit's bit 5, and so is
   0 for the 32-bit form as well: the normal form is the 32-bit form, on the same register
   (GNU `as` encodes `tbz x0, #3` the same way).
4. *Logical immediates.* The word holds the `w`-bit pattern: a 32-bit immediate may be written
   negative (`-2` is `0xfffffffe`), and becomes its value in `[0, 2^32)`; a 64-bit one is its
   `Int64` already.
5. *The `.tlsdesccall` marker*, a relocation only: the normal form is the plain `blr`.

Nothing else is lost. Every other field is a distinct bit pattern (registers, including `sp`
and the zero register in their positions; shift and extend types and amounts; widths of
operations, registers and accesses; conditions; `nzcv`; bitfield, `extr` and `tbz` bit
numbers; `brk`/`udf` immediates; prefetch operations; pre-, post- or no indexing; `ret`'s
register, which `ret` without one leaves as `x30` in the AST already).

**Only encodable, resolvable instructions are rewritten.** `normalise` first runs the encoder
and resolves its fragment at `pc` under `S`; if either fails, `i` is returned unchanged, and
only otherwise are the rules above applied (`normaliseCore`). So normalising never turns a
form the encoder refuses (`and w0, w1, #0x100000001`, an out-of-range constant expression,
`tbz x0, #64`) into a different, valid one, and never touches a field whose symbol (or table
entry) `S` does not define or whose fixup is out of range.
-/

@[expose] public section

namespace AArch64Asm.Decode

open Kraken.AArch64
open AArch64Asm.Encode

/-- A constant field (`constOf`) as the literal it folds to; anything else unchanged. -/
def fold (e : ConstExpr) : ConstExpr :=
  match constOf e with
  | .ok v => imm v
  | .error _ => e

/-- A logical immediate of an operation of width `w` as its `w`-bit value. -/
def logicalConst (w : RegWidth) (e : ConstExpr) : ConstExpr :=
  match constOf e with
  | .ok v => imm (bitsOf v (widthBits w))
  | .error _ => e

/-- The symbol map of a normalisation: `S k l`, the address (or table entry) a fixup of kind
`k` against `l` uses. -/
abbrev SymMap := RelocKind → Kraken.Label → Option Int

/-- A PC-relative target of relocation kind `k` (`relTarget`): `sym + k` resolved to the
relocation's value at `pc`; a literal displacement unchanged. -/
def target (S : SymMap) (pc : Int) (k : RelocKind) (e : ConstExpr) : ConstExpr :=
  match relTarget e with
  | .ok (.inr (s, a)) =>
    match S k s with
    | some x => imm (RelocKind.value k (x + a) pc)
    | none => e
  | _ => e

/-- An `adrp` target: `sym + k` or `:pg_hi21:(sym + k)`, resolved to the page displacement;
a modifier's page of `s` (`:got:s`, `:gottprel:s`, `:tlsdesc:s`), to the page displacement of
its table's entry. -/
def adrpTarget (S : SymMap) (pc : Int) (e : ConstExpr) : ConstExpr :=
  match e with
  | .pg_hi21 (.sym m s) =>
    match RelocKind.modPage m with
    | some k =>
      match S k s with
      | some x => imm (RelocKind.value k x pc)
      | none => e
    | none => e
  | .pg_hi21 e' => target S pc .adrPrelPgHi21 e'
  | e => target S pc .adrPrelPgHi21 e

/-- A load's or store's unsigned offset, which takes `:lo12:` with relocation kind `k`:
`:lo12:(sym + k)` resolved to the low 12 bits of `S + A`, and a modifier's low 12 bits of `s`
(`:got_lo12:s`, `:gottprel_lo12:s`, `:tlsdesc_lo12:s`; the encoder takes them only in a 64-bit
`ldr`) to the low 12 bits of its table's entry; a constant folded. -/
def lo12Field (S : SymMap) (k : RelocKind) (e : ConstExpr) : ConstExpr :=
  match e with
  | .lo12 (.sym m s) =>
    match RelocKind.modLd64 m with
    | some k' =>
      match S k' s with
      | some x => imm (RelocKind.value k' x 0 % 4096)
      | none => e
    | none => e
  | .lo12 e' =>
    match symOf e e' with
    | .ok (s, a) =>
      match S k s with
      | some x => imm (RelocKind.value k (x + a) 0 % 4096)
      | none => e
    | .error _ => e
  | e => fold e

/-- An `add` immediate: a `:lo12:` operand (`addLo12`: `:lo12:(sym + k)`, `:tprel_lo12_nc:`,
`:tlsdesc_lo12:`) resolved to the low 12 bits of its kind's target, `:tprel_hi12:(s + k)`
(`tprelOf`) to bits 23 to 12 of `TPREL(s) + k`; a constant folded. -/
def addImm (S : SymMap) (e : ConstExpr) : ConstExpr :=
  match e with
  | .lo12 e' =>
    match addLo12 e e' with
    | .ok (k, s, a) =>
      match S k s with
      | some x => imm (RelocKind.value k (x + a) 0 % 4096)
      | none => e
    | .error _ => e
  | .hi12 e' =>
    match tprelOf e e' with
    | .ok (s, a) =>
      match S .tlsleAddTprelHi12 s with
      | some x => imm (RelocKind.value .tlsleAddTprelHi12 (x + a) 0 / 4096)
      | none => e
    | .error _ => e
  | e => fold e

/-- An arithmetic immediate operand (`add` takes `:lo12:` and `:tprel_hi12:`). -/
def normImm (S : SymMap) : ExtOrImmReg → ExtOrImmReg
  | .imm ⟨i, sh⟩ => .imm ⟨addImm S i, sh⟩
  | e => e

/-- A single load's or store's address, for an access of `2 ^ size` bytes. -/
def normAddr (S : SymMap) (size : Nat) (a : AddrExpr) : AddrExpr :=
  match a.off with
  | .imm ⟨i, none⟩ => { a with off := .imm ⟨lo12Field S (.ldstLo12 size) i, none⟩ }
  | .imm ⟨i, ix⟩ => { a with off := .imm ⟨fold i, ix⟩ }
  | .reg _ => a

/-- A pair's address (no `:lo12:`). -/
def normPairAddr (a : AddrExpr) : AddrExpr :=
  match a.off with
  | .imm ⟨i, ix⟩ => { a with off := .imm ⟨fold i, ix⟩ }
  | .reg _ => a

/-- An unscaled address. -/
def normUnscaled (a : UnscaledAddrExpr) : UnscaledAddrExpr := { a with imm := fold a.imm }

/-- A load from a single address (literal loads are refused: unchanged). -/
def normAddrOrLit (S : SymMap) (size : Nat) : AddrOrLit → AddrOrLit
  | .addr a => .addr (normAddr S size a)
  | l => l

/-- `normalise` of the loads and stores. -/
def normaliseMem (S : SymMap) : {w : RegWidth} → Operation w → Operation w
  | w, .LDR d a => .LDR d (normAddrOrLit S (regSize w) a)
  | w, .STR s a => .STR s (normAddr S (regSize w) a)
  | _, .LDUR d a => .LDUR d (normUnscaled a)
  | _, .STUR s a => .STUR s (normUnscaled a)
  | _, .LDP d1 d2 a => .LDP d1 d2 (normPairAddr a)
  | _, .STP s1 s2 a => .STP s1 s2 (normPairAddr a)
  | _, .LDRB d a => .LDRB d (normAddr S 0 a)
  | _, .LDURB d a => .LDURB d (normUnscaled a)
  | _, .STRB s a => .STRB s (normAddr S 0 a)
  | _, .STURB s a => .STURB s (normUnscaled a)
  | _, .LDRSB d a => .LDRSB d (normAddr S 0 a)
  | _, .LDURSB d a => .LDURSB d (normUnscaled a)
  | _, .LDRH d a => .LDRH d (normAddr S 1 a)
  | _, .LDURH d a => .LDURH d (normUnscaled a)
  | _, .STRH s a => .STRH s (normAddr S 1 a)
  | _, .STURH s a => .STURH s (normUnscaled a)
  | _, .LDRSH d a => .LDRSH d (normAddr S 1 a)
  | _, .LDURSH d a => .LDURSH d (normUnscaled a)
  | _, .LDRSW d a => .LDRSW d (normAddrOrLit S 2 a)
  | _, .LDURSW d a => .LDURSW d (normUnscaled a)
  | _, .LDPSW d1 d2 a => .LDPSW d1 d2 (normPairAddr a)
  | _, .PRFM p a => .PRFM p (normAddr S 3 a)
  | _, op => op

/-- `normalise` of the data-processing instructions with constant fields. -/
def normaliseData (S : SymMap) : {w : RegWidth} → Operation w → Operation w
  | _, .ADD_e d s1 s2 => .ADD_e d s1 (normImm S s2)
  | _, .ADDS_e d s1 s2 => .ADDS_e d s1 (normImm S s2)
  | _, .SUB_e d s1 s2 => .SUB_e d s1 (normImm S s2)
  | _, .SUBS_e d s1 s2 => .SUBS_e d s1 (normImm S s2)
  | w, .AND_i d s1 i => .AND_i d s1 (logicalConst w i)
  | w, .ANDS_i d s1 i => .ANDS_i d s1 (logicalConst w i)
  | w, .ORR_i d s1 i => .ORR_i d s1 (logicalConst w i)
  | w, .EOR_i d s1 i => .EOR_i d s1 (logicalConst w i)
  | _, .MOVZ d i sh => .MOVZ d (fold i) sh
  | _, .MOVK d i sh => .MOVK d (fold i) sh
  | _, .MOVN d i sh => .MOVN d (fold i) sh
  | _, op => op

/-- `normalise` of the PC-relative instructions, at `pc`, of `nop` and `tbz`/`tbnz`, whose
widths change, and of `blr` marked `.tlsdesccall`, which loses its marker. -/
def normaliseBranch (S : SymMap) (pc : Int) : {w : RegWidth} → Operation w → Instr
  | _, .ADR d t => ⟨.W64, .ADR d (target S pc .adrPrelLo21 t)⟩
  | _, .ADRP d t => ⟨.W64, .ADRP d (adrpTarget S pc t)⟩
  | _, .B t => ⟨.W64, .B (target S pc .jump26 t)⟩
  | _, .BL t => ⟨.W64, .BL (target S pc .call26 t)⟩
  | _, .B_cond c t => ⟨.W64, .B_cond c (target S pc .condbr19 t)⟩
  | w, .CBZ r t => ⟨w, .CBZ r (target S pc .condbr19 t)⟩
  | w, .CBNZ r t => ⟨w, .CBNZ r (target S pc .condbr19 t)⟩
  | w, .TBZ (.low r _) bit t =>
    if bit < 32 then ⟨.W32, .TBZ (.low r .W32) bit (target S pc .tstbr14 t)⟩
    else ⟨w, .TBZ (.low r w) bit (target S pc .tstbr14 t)⟩
  | w, .TBNZ (.low r _) bit t =>
    if bit < 32 then ⟨.W32, .TBNZ (.low r .W32) bit (target S pc .tstbr14 t)⟩
    else ⟨w, .TBNZ (.low r w) bit (target S pc .tstbr14 t)⟩
  | _, .NOP => ⟨.W64, .NOP⟩
  | _, .BLR_tlsdesc _ r => ⟨.W64, .BLR r⟩
  | w, op => ⟨w, normaliseData S (normaliseMem S op)⟩

/-- The canonical form of an instruction, by the rules of the module docstring, whether or not
it encodes: `normalise` applies it only to an instruction that encodes and resolves. -/
def normaliseCore (S : SymMap) (pc : Int) (i : Instr) : Instr :=
  normaliseBranch S pc i.operation

/-- The instruction the decoder gives back for `i`, encoded and resolved at `pc` under the
symbol map `S`; `i` itself if the encoder refuses it or its fixup does not resolve (see the
module docstring). -/
def normalise (S : SymMap) (pc : Int) (i : Instr) : Instr :=
  match encode i with
  | .ok f =>
    match f.resolveWith S pc with
    | .ok _ => normaliseCore S pc i
    | .error _ => i
  | .error _ => i

end AArch64Asm.Decode
