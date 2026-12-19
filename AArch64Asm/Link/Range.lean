/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Link.Model
public import AArch64Asm.Encode.Encode

/-!
# Range: the relocations the code model allows are representable

The encoder's `Fixup.valueWith S pc f` (in `VerifiedAsm.Encode`) is the static linker's
arithmetic: `RelocKind.value`, from the target `S + A` and the place `P` (`Page(S + A) - Page(P)`
for the page kinds, `S + A - P` for the other PC-relative ones, `S + A` otherwise, in 64-bit
arithmetic), and `RelocKind.apply` packs it into the field, checking its range, scale and
alignment as the linker does. The kind-level arithmetic is `RelocKind.apply_ok`: a value in the
kind's range (`RelocKind.InRange`) whose target is aligned to the kind's scale
(`RelocKind.lo12Scale`) is patched into every word of the kind's width, and its fields hold the
value's bits (`RelocKind.Writes`); `Fixup.valueWith_ok` lifts it to a fixup under any symbol map,
and so to the TLS kinds against supplied tables (milestone 20 step 20.7; the link model's TLS
tables are step 20.8's): `Fixup.withLink_tprel_value_ok`, the value of `TPREL(S) + A` for every
`T`, and `Fixup.withLink_indirect_value_ok`, the value of the unadjusted entry of `I` or `D`,
for a fixup with addend 0 (these kinds take none). With the link
model's values (`LinkModel.relocSym`: the binding, the GOT slot for the GOT kinds, for
`CALL26`/`JUMP26` the call site's destination less the addend, and for the TLS classes the
selected definition's `TPREL`, its initial-exec slot or its descriptor):

* `CodeModel.kindOk cm iePic remote k`: the kinds the code model allows for a name that is remote
  (`LinkCore.remote`: indirect and not `inUnit`) or not, with the initial-exec opt-in `iePic`
  (`Target.iePic`): `ABS32` only under `nonPic` and for a name that is not remote; the other
  `direct` kinds (`ADR_PREL_PG_HI21`, the `:lo12:` kinds, `PREL32`/`PREL64`, and the local-only
  branch kinds) only for a name that is not remote; the GOT kinds, `ABS64`, `CALL26` and `JUMP26`
  always; the local-exec kinds only in an executable (`nonPic`, `pie`) and for a name that is not
  remote; the initial-exec kinds in an executable, and under `pic` with `iePic`; the descriptor
  kinds only under `pic` (`RelocKind.remoteDep` says which kinds depend on the name);
* `LinkModel.SmallModel`: the small-model assumption's part about the whole link (PLAN.md,
  *Code models*): the GOT slots 8-aligned (`gotAlign`, for `LD64_GOT_LO12_NC`'s scaled offset),
  and so the initial-exec slots and the descriptors (`gottprelAlign`, `tlsdescAlign`, for
  `TLSIE_LD64_GOTTPREL_LO12_NC`'s and `TLSDESC_LD64_LO12`'s), whatever the alignment of the
  thread-local object itself;
* `RelocKind.InRange`: the bound each relocation class needs of its target `S + A`, addend included
  (for local-exec, `TPREL(S) + A` in `[0, 2 ^ 24)` for `TLSLE_ADD_TPREL_HI12`),
  and its place, per fixup (no binding is padded by an addend, and no window is imposed): for the
  page kinds `Page(S + A) - Page(P)` in `[-2 ^ 32, 2 ^ 32)`, AAELF64's range (`2 ^ 32` excluded;
  a page displacement is a multiple of 4096, so its endpoints are `-2 ^ 32` and `2 ^ 32 - 4096`), of
  which a 4 GiB window at a page boundary holding both is a sufficient condition
  (`RelocKind.inRange_page_of_window`); `-2 ^ 31 ≤ S + A - P < 2 ^ 31` for `PREL32`;
  `-2 ^ 31 ≤ S + A < 2 ^ 32` for `ABS32`; nothing for the kinds the linker does not check for
  overflow (`RelocKind.checked`: `ABS64`, `PREL64`, the `:lo12:` kinds), whose value is the exact
  one modulo `2 ^ 64`; the reach, and for the branches a multiple of 4, for `CALL26`, `JUMP26` and
  the local-only `CONDBR19`, `TSTBR14` and `ADR_PREL_LO21`. **GNU `ld` checks the range of
  `ADR_PREL_PG_HI21` but never that of `ADR_GOT_PAGE`** (black box, 2.42, 2.45.1 and 2.46: past ±4
  GiB the page silently wraps, the link oracle's `got-fwd-over` case), so for a GOT page the bound
  is an unchecked hypothesis on the final layout, which the link unit's size does not guarantee
  (two addresses less than 4 GiB apart can have pages 4 GiB apart): the page displacement from the
  `adrp` to the GOT slot fits (exactly `-2 ^ 32` included), of which a 4 GiB window at a page
  boundary holding both is a sufficient condition (`inRange_page_of_window`). For
  `CALL26`/`JUMP26` the target is the
  branch's actual target `T l A P`, keyed by the place (`LinkModel.relocSym`): `l + A` in reach,
  `PLT(l) + A` through a PLT entry (`ld` applies the addend to the stub's entry: an offset from it,
  not necessarily inside it), else a veneer's entry. GNU
  `ld` branches to a veneer's entry with no addend, and the veneer goes to `l + A` (black box, 2.42
  and 2.45.1, `tests/aarch64/veneer.sh`). That is the target only: that going through the veneer
  or the PLT entry reaches the binding is the lowering theorems' `Veneer` assumption
  (`AArch64Asm.Link.Lowering`), for the zero-addend calls the emitters make, and nothing here
  claims `PLT(l) + A` reaches the binding plus `A`; with two addends to one symbol out of
  reach, `ld` sends both calls through one veneer, which the checker refuses within a program
  (`Interface.sharedVeneers`) and is a whole-link requirement across objects
  (docs/ASM-aarch64.md). The local-only kinds are never emitted against a name of another section by
  a checked program (the branch-target checks); `as` resolves them;
* **scaled `:lo12:` alignment** (hypothesis `hAl`): `S + A` a multiple of the access size for
  `LDST16`/`32`/`64_ABS_LO12_NC`; for `LD64_GOT_LO12_NC` the model's `gotAlign` and the zero
  addend give it, and for the initial-exec and descriptor loads the slot's (`gottprelAlign`,
  `tlsdescAlign`) and the zero addend. For labels and common symbols of the program the checker's layout facts
  discharge it given the fixup's placement (`AArch64Asm.CheckedProgram.relocs_ok`);
* `Fixup.value_ok`: then every fixup whose lookup succeeds (`hS`, a premise: the model may lack
  a binding, slot or destination), with, for a GOT kind, addend 0, and in its kind's range,
  resolves to the linker's value, `RelocKind.value` (the exact value, `RelocKind.exact`, in
  64-bit arithmetic: modulo `2 ^ 64`), which every word of the kind's width takes
  (`RelocKind.apply` succeeds) and holds: each field of the kind holds the low bits of its part
  of the value (`RelocKind.Writes`), so a kind the linker does not check for overflow writes its
  low bits. The statement is **arithmetic relative to the model**: the place and the branch
  targets are the caller's, and it is not a guarantee about the linked image's values. That they
  are the image's is the image assumption (`AArch64Asm.Link.Relocs`), not formalised and tested
  empirically (`tests/aarch64/veneer.sh`; the AArch64 link oracle, 16.9).

`AArch64Asm.Link.Relocs` connects this to the program: a checked program's relocations are
`kindOk`, and resolve (`Program.relocs_ok`), in its allocated sections. The link model's values
are run-time addresses; a relocation in a non-allocated section (never loaded, never relocated by
the loader) is resolved by `ld` against link-time ones, which differ by a PIE's or shared
object's load bias, so the program-level theorems do not cover it.
-/

@[expose] public section
open VerifiedAsm

namespace AArch64Asm

open Encode (RelocKind page)
open VerifiedAsm.Encode (Fixup packField Overflow readLe setBits)

/-! ## The kinds the code model allows -/

/-- The kinds that need the symbol's address fixed at link time and near the code: the
`adrp` page, the `:lo12:` kinds (whose page the `adrp` fixes), `ABS32`, `PREL32`/`PREL64` and
the branches that reach only within a section (`CONDBR19`, `TSTBR14`, `ADR_PREL_LO21`). -/
def Encode.RelocKind.direct : RelocKind → Bool
  | .adrPrelPgHi21 | .addAbsLo12Nc | .ldst8AbsLo12Nc | .ldst16AbsLo12Nc | .ldst32AbsLo12Nc
  | .ldst64AbsLo12Nc | .abs32 | .prel32 | .prel64 | .condbr19 | .tstbr14 | .adrPrelLo21 => true
  | _ => false

/-- The kinds the code model allows under `cm`, with the initial-exec opt-in `iePic`, for a name
that is remote (`remote`) or not (see the module documentation). -/
def CodeModel.kindOk (cm : CodeModel) (iePic remote : Bool) : RelocKind → Bool
  | .abs32 => cm == .nonPic && !remote
  | k => match k.targetClass with
    | .tprel => cm != .pic && !remote
    | .gottprel => cm != .pic || iePic
    | .tlsdesc => cm == .pic
    | .plain | .got => !k.direct || !remote

/-- The kinds whose permission depends on whether the name is remote: the `direct` ones, and the
local-exec ones (`TPREL` is the unit's own offset). -/
def Encode.RelocKind.remoteDep (k : RelocKind) : Bool :=
  k.direct || k.targetClass == .tprel

/-- A kind that depends on the name is refused for a remote one. -/
theorem CodeModel.kindOk_true_of_dep (cm : CodeModel) (iePic : Bool) {k : RelocKind}
    (h : k.remoteDep = true) : CodeModel.kindOk cm iePic true k = false := by
  cases k <;> simp_all [CodeModel.kindOk, Encode.RelocKind.remoteDep, Encode.RelocKind.direct,
    Encode.RelocKind.targetClass]

/-- The permission of a kind that does not depend on the name is the same for every name. -/
theorem CodeModel.kindOk_indep (cm : CodeModel) (iePic : Bool) {k : RelocKind}
    (h : k.remoteDep = false) (remote remote' : Bool) :
    CodeModel.kindOk cm iePic remote k = CodeModel.kindOk cm iePic remote' k := by
  cases k <;> simp_all [CodeModel.kindOk, Encode.RelocKind.remoteDep, Encode.RelocKind.direct,
    Encode.RelocKind.targetClass]

/-- A kind that is neither `direct` nor TLS is allowed for every name. -/
theorem CodeModel.kindOk_of_not_direct (cm : CodeModel) (iePic remote : Bool) {k : RelocKind}
    (h : k.direct = false) (ht : k.targetClass.tls = false) :
    CodeModel.kindOk cm iePic remote k = true := by
  cases k <;> simp_all [CodeModel.kindOk, Encode.RelocKind.direct, Encode.RelocKind.targetClass,
    VerifiedAsm.Encode.TargetClass.tls]

/-- The local-exec kinds: only in an executable, for a name that is not remote. -/
theorem CodeModel.kindOk_tprel (cm : CodeModel) (iePic remote : Bool) {k : RelocKind}
    (h : k.targetClass = .tprel) :
    CodeModel.kindOk cm iePic remote k = (cm != .pic && !remote) := by
  cases k <;> simp_all [CodeModel.kindOk, Encode.RelocKind.targetClass]

/-- The initial-exec kinds: in an executable, and under `pic` with the opt-in. -/
theorem CodeModel.kindOk_gottprel (cm : CodeModel) (iePic remote : Bool) {k : RelocKind}
    (h : k.targetClass = .gottprel) : CodeModel.kindOk cm iePic remote k = (cm != .pic || iePic) := by
  cases k <;> simp_all [CodeModel.kindOk, Encode.RelocKind.targetClass]

/-- The descriptor kinds: only under `pic`. -/
theorem CodeModel.kindOk_tlsdesc (cm : CodeModel) (iePic remote : Bool) {k : RelocKind}
    (h : k.targetClass = .tlsdesc) : CodeModel.kindOk cm iePic remote k = (cm == .pic) := by
  cases k <;> simp_all [CodeModel.kindOk, Encode.RelocKind.targetClass]

/-! ## The relocation classes -/

/-- The kinds the linker resolves per call site, against the definition, a PLT entry or a
veneer: `CALL26` and `JUMP26`. -/
def Encode.RelocKind.veneered : RelocKind → Bool
  | .call26 | .jump26 => true
  | _ => false

/-- The scale of a `:lo12:` kind's field: `S + A` must be a multiple of it (1 for the other
kinds). -/
def Encode.RelocKind.lo12Scale : RelocKind → Nat
  | .ldst16AbsLo12Nc => 2
  | .ldst32AbsLo12Nc => 4
  | .ldst64AbsLo12Nc | .ld64GotLo12Nc | .tlsieLd64GottprelLo12Nc | .tlsdescLd64Lo12 => 8
  | _ => 1

/-- The scaled `:lo12:` kinds of the program's own accesses, whose alignment the code-model
checker checks at the layout (`Interface.lo12AlignErrors`): not the GOT's or the TLS slots'. -/
def Encode.RelocKind.ldstScaled : RelocKind → Bool
  | .ldst16AbsLo12Nc | .ldst32AbsLo12Nc | .ldst64AbsLo12Nc => true
  | _ => false

/-- The exact value of a relocation of kind `k`, from the target `S + A` and the place `P`, in
unbounded arithmetic: `Page(S + A) - Page(P)`, `S + A - P` or `S + A`. `RelocKind.value` is it
modulo `2 ^ 64` (`value_eq_bmod`). -/
def Encode.RelocKind.exact (k : RelocKind) (target place : Int) : Int :=
  match k with
  | .adrPrelPgHi21 | .adrGotPage | .tlsieAdrGottprelPage21 | .tlsdescAdrPage21 =>
    page target - page place
  | k => if k.pcrel then target - place else target

theorem Encode.RelocKind.value_eq_bmod (k : RelocKind) (target place : Int) :
    k.value target place = Int.bmod (k.exact target place) (2 ^ 64) := by
  cases k <;> rfl

/-! ## The small model -/

/-- `x` lies in the 4 GiB window `[lo, lo + 2 ^ 32)`. -/
def InWindow (lo x : Int) : Prop := lo ≤ x ∧ x < lo + 2 ^ 32

/-- The range AAELF64's overflow checks ask of the value `v` the linker computes for kind `k`: for
the page kinds a page displacement in `[-2 ^ 32, 2 ^ 32)`, for the branches and `adr` the kind's
reach (and for the branches a multiple of 4), for `PREL32` and `ABS32` the field's range, and for
`TLSLE_ADD_TPREL_HI12` AAELF64's `[0, 2 ^ 24)`. The kinds with no overflow check
(`RelocKind.checked`: `ABS64`, `PREL64`, the `:lo12:` kinds and `TLSDESC_CALL`) have none, and write
the low bits of any value. **Range only, not patchability**: `apply` also needs the alignment the
field's scale implies, which `Fits` does not say: `adrPrelPgHi21.Fits 1` holds, but `apply` refuses
1, which is not a multiple of 4096, and a scaled `:lo12:` kind refuses a value that is not a
multiple of its access size. `Fixup.value_ok` gets those facts separately (a page displacement is
always a multiple of 4096; the hypothesis `hAl` for `:lo12:`). -/ def Encode.RelocKind.Fits (k :
RelocKind) (v : Int) : Prop :=
  match k with
  | .adrPrelPgHi21 | .adrGotPage | .tlsieAdrGottprelPage21 | .tlsdescAdrPage21 =>
    -2 ^ 32 ≤ v ∧ v < 2 ^ 32
  | .tlsleAddTprelHi12 => 0 ≤ v ∧ v < 2 ^ 24
  | .call26 | .jump26 => -2 ^ 27 ≤ v ∧ v < 2 ^ 27 ∧ v % 4 = 0
  | .condbr19 => -2 ^ 20 ≤ v ∧ v < 2 ^ 20 ∧ v % 4 = 0
  | .tstbr14 => -2 ^ 15 ≤ v ∧ v < 2 ^ 15 ∧ v % 4 = 0
  | .adrPrelLo21 => -2 ^ 20 ≤ v ∧ v < 2 ^ 20
  | .prel32 => -2 ^ 31 ≤ v ∧ v < 2 ^ 31
  | .abs32 => -2 ^ 31 ≤ v ∧ v < 2 ^ 32
  | _ => True

instance (k : RelocKind) (v : Int) : Decidable (k.Fits v) := by
  cases k <;> simp only [Encode.RelocKind.Fits] <;> infer_instance

/-- The range a fixup of kind `k` needs of its target `t` (`S + A`; for `CALL26`/`JUMP26` the
branch's target, see `LinkModel.relocSym`) and its place `p`, one bound per relocation class
(see the module documentation): the value the linker computes, `RelocKind.value`, in 64-bit
arithmetic (`Page(t) - Page(p)`, `t - p` or `t`, reduced modulo `2 ^ 64` to the signed range, so
that an address given unsigned or signed is the same address), fits the field
(`RelocKind.Fits`). **For `ADR_GOT_PAGE` it is unchecked by GNU `ld`**, which silently wraps past
it; a 4 GiB window at a page boundary holding the target and the place is a sufficient condition
for the page kinds (`RelocKind.inRange_page_of_window`). Each bound is on what that kind's value
depends on: a branch's only on its target and place, not on the binding or the addend it came
from. -/
def Encode.RelocKind.InRange (k : RelocKind) (t p : Int) : Prop := k.Fits (k.value t p)

instance (k : RelocKind) (t p : Int) : Decidable (k.InRange t p) :=
  inferInstanceAs (Decidable (k.Fits (k.value t p)))

/-- The kinds whose field the linker checks for overflow (AAELF64): all but `ABS64`, `PREL64`,
the `:lo12:` kinds (`_NC`, `LD64_GOT_LO12_NC`, and the TLS ones: `TLSLE_ADD_TPREL_LO12_NC`,
`TLSIE_LD64_GOTTPREL_LO12_NC`, `TLSDESC_LD64_LO12` and `TLSDESC_ADD_LO12`), which write the low
bits of the 64-bit value, whatever it is, and the marker `TLSDESC_CALL`, which writes nothing. -/
def Encode.RelocKind.checked : RelocKind → Bool
  | .abs64 | .prel64 | .addAbsLo12Nc | .ldst8AbsLo12Nc | .ldst16AbsLo12Nc | .ldst32AbsLo12Nc
  | .ldst64AbsLo12Nc | .ld64GotLo12Nc | .tlsleAddTprelLo12Nc | .tlsieLd64GottprelLo12Nc
  | .tlsdescLd64Lo12 | .tlsdescAddLo12 | .tlsdescCall => false
  | _ => true

/-- The `width` bits of the little-endian word `w` from bit `lo`. -/
def fieldBits (w : List UInt8) (lo width : Nat) : Nat :=
  VerifiedAsm.Encode.readLe w / 2 ^ lo % 2 ^ width

/-- The fields `RelocKind.apply` writes for the value `v`, as `(lo, width, x)`: the `width` bits
from bit `lo` hold the low `width` bits of `x` (AAELF64's instruction fields): a branch's
`imm26`, `imm19` or `imm14`, `v / 4`; `adr`'s `immlo` (bits 30 and 29), `v`, and `immhi` (bits 23
to 5), `v / 4`; `adrp`'s, the same of the page number `v / 4096`; a `:lo12:` kind's `imm12`,
`v`'s bits 11 to 0, scaled by the access size; `TLSLE_ADD_TPREL_HI12`'s `imm12`, `v`'s bits 23
to 12; a data word, all of `v`'s 64 or 32 bits; `TLSDESC_CALL`, none. -/
def Encode.RelocKind.fields (k : RelocKind) (v : Int) : List (Nat × Nat × Int) :=
  match k with
  | .call26 | .jump26 => [(0, 26, v / 4)]
  | .condbr19 => [(5, 19, v / 4)]
  | .tstbr14 => [(5, 14, v / 4)]
  | .adrPrelLo21 => [(29, 2, v), (5, 19, v / 4)]
  | .adrPrelPgHi21 | .adrGotPage | .tlsieAdrGottprelPage21 | .tlsdescAdrPage21 =>
    [(29, 2, v / 4096), (5, 19, v / 16384)]
  | .addAbsLo12Nc | .ldst8AbsLo12Nc | .tlsleAddTprelLo12Nc | .tlsdescAddLo12 =>
    [(10, 12, v % 4096)]
  | .tlsleAddTprelHi12 => [(10, 12, v / 4096)]
  | .ldst16AbsLo12Nc => [(10, 12, v % 4096 / 2)]
  | .ldst32AbsLo12Nc => [(10, 12, v % 4096 / 4)]
  | .ldst64AbsLo12Nc | .ld64GotLo12Nc | .tlsieLd64GottprelLo12Nc | .tlsdescLd64Lo12 =>
    [(10, 12, v % 4096 / 8)]
  | .abs64 | .prel64 => [(0, 64, v)]
  | .abs32 | .prel32 => [(0, 32, v)]
  | .tlsdescCall => []

/-- The patched word `w` holds the value `v` in the fields of kind `k` (`RelocKind.fields`). -/
def Encode.RelocKind.Writes (k : RelocKind) (v : Int) (w : List UInt8) : Prop :=
  ∀ e ∈ k.fields v, (fieldBits w e.1 e.2.1 : Int) = e.2.2 % 2 ^ e.2.1

instance (k : RelocKind) (v : Int) (w : List UInt8) : Decidable (k.Writes v w) :=
  inferInstanceAs (Decidable (∀ e ∈ k.fields v, _))

/-- Reducing modulo `2 ^ 64` keeps the residue modulo 8 and 4096. -/
theorem bmod_emod_eight (x : Int) : Int.bmod x (2 ^ 64) % 8 = x % 8 := by
  unfold Int.bmod; dsimp only; split <;> omega

theorem bmod_emod_page (x : Int) : Int.bmod x (2 ^ 64) % 4096 = x % 4096 := by
  unfold Int.bmod; dsimp only; split <;> omega

/-- The small-model assumption for `M`, the part about the whole link (see the module
documentation; the bounds that relate a fixup's target, addend included, to its place are per
fixup, `RelocKind.InRange`). -/
structure LinkModel.SmallModel (M : Link.LinkModel) : Prop where
  /-- The GOT slots are 8-aligned (ELF64: the GOT is an array of 8-byte words). -/
  gotAlign : ∀ l x, M.got l = some x → x.toInt % 8 = 0
  /-- The initial-exec slots, GOT words, are 8-aligned. -/
  gottprelAlign : ∀ l x, M.gottprel l = some x → x.toInt % 8 = 0
  /-- The TLS descriptors, pairs of GOT words, are 8-aligned. -/
  tlsdescAlign : ∀ l x, M.tlsdesc l = some x → x.toInt % 8 = 0

namespace Link.LinkModel

/-- `S` for a fixup of kind `k` against `l` with addend `A` at place `P` (`Fixup.valueWith`'s
symbol map, per fixup), by its class (`RelocKind.targetClass`): for the TLS classes, the selected
definition's offset from the thread pointer (`LinkModel.tprel`, local-exec), the address of its
initial-exec slot (`gottprel`) or of its descriptor (`tlsdesc`); the GOT slot for the GOT kinds, the binding for the
kinds that are not `CALL26`/`JUMP26` (for `ABS64`, `LinkModel.absValue`: 0 for a nullable name
nothing binds, `null` saying which names are nullable; the checker allows no other kind but the
GOT ones against such a name), and for those (`RelocKind.veneered`) `T l A P - A`, where
`T l A P` is the actual target of the branch at `P`, addend included: `l + A` itself when it is
in reach; `PLT(l) + A`, an offset of `A` from the PLT entry, through it (GNU `ld` applies the
addend to the stub's entry, black box,
2.42 and 2.45.1, `tests/aarch64/veneer.sh`: `bl ext+4` goes to `ext@plt+4`); or, out of reach,
a veneer's entry, which already accounts for the addend (black box, 2.42 and 2.45.1: the branch
goes to the veneer's entry, with no addend, and the veneer to `l + A`). Two sites with the same
symbol and addend may have different targets (one in reach, one through a veneer), so `T` is
keyed by the place. The field's `S + A` is the target. -/
def relocSym (M : Link.LinkModel) (null : Kraken.Label → Bool)
    (T : Kraken.Label → Int → Int → Option Int) (A P : Int) (k : RelocKind) (l : Kraken.Label) :
    Option Int :=
  match k.targetClass with
  | .plain =>
    if k.veneered then (T l A P).map (· - A)
    else if k == .abs64 then M.absValue null l else M.symValue l
  | .got => M.gotValue l
  | .tprel => (M.tprel l).map Int64.toInt
  | .gottprel => (M.gottprel l).map Int64.toInt
  | .tlsdesc => (M.tlsdesc l).map Int64.toInt

end Link.LinkModel

/-! ## Arithmetic -/

/-- The pages of two addresses of a 4 GiB window starting at a page boundary are less than
`2 ^ 32` apart. -/
theorem page_delta {lo x y : Int} (hlo : lo % 4096 = 0) (hx : lo ≤ x ∧ x < lo + 2 ^ 32)
    (hy : lo ≤ y ∧ y < lo + 2 ^ 32) :
    -2 ^ 32 < page x - page y ∧ page x - page y < 2 ^ 32 ∧ (page x - page y) % 4096 = 0 := by
  simp only [page]; omega

/-- A 4 GiB window at a page boundary holding a page kind's target and place is sufficient for
its range (`RelocKind.InRange`). The text, data and GOT of the link unit within 4 GiB are not
enough on their own: the target, addend included, must be in the window too. -/
theorem Encode.RelocKind.inRange_page_of_window {k : RelocKind}
    (hk : k = .adrPrelPgHi21 ∨ k = .adrGotPage ∨ k = .tlsieAdrGottprelPage21 ∨
      k = .tlsdescAdrPage21) {lo t p : Int} (hlo : lo % 4096 = 0)
    (ht : InWindow lo t) (hp : InWindow lo p) : k.InRange t p := by
  obtain ⟨h1, h2, -⟩ := page_delta hlo ht hp
  have e : Int.bmod (page t - page p) (2 ^ 64) = page t - page p :=
    Int.bmod_eq_of_le (by omega) (by omega)
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [RelocKind.InRange, RelocKind.Fits, RelocKind.value_eq_bmod, RelocKind.exact, e] <;>
    omega

theorem bmod_eq_of_small {v : Int} (h1 : -2 ^ 63 ≤ v) (h2 : v < 2 ^ 63) : Int.bmod v (2 ^ 64) = v :=
  Int.bmod_eq_of_le (by omega) (by omega)

theorem le_length (n : Nat) (v : Int) : (Elf.le n v).length = n := by
  simp [Elf.le]

theorem readLe_cons (b : UInt8) (w : List UInt8) : readLe (b :: w) = readLe w * 256 + b.toNat := rfl

theorem pow8_succ (n : Nat) : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) * 256 := by
  rw [Nat.mul_succ, Nat.pow_add]

/-- A word of `n` bytes holds a number below `2 ^ (8 n)`. -/
theorem readLe_lt (w : List UInt8) : readLe w < 2 ^ (8 * w.length) := by
  induction w with
  | nil => simp [readLe]
  | cons b w ih =>
    rw [readLe_cons, List.length_cons, pow8_succ]
    have := b.toNat_lt
    omega

theorem readLe_map (n u : Nat) :
    readLe ((List.range n).map fun i => (u / 2 ^ (8 * i) % 256).toUInt8) = u % 2 ^ (8 * n) := by
  induction n generalizing u with
  | zero => simp [readLe, Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, readLe_cons]
    have e : ((fun i => (u / 2 ^ (8 * i) % 256).toUInt8) ∘ Nat.succ) =
        fun i => (u / 256 / 2 ^ (8 * i) % 256).toUInt8 := by
      funext i
      rw [Function.comp, Nat.div_div_eq_div_mul, Nat.succ_eq_add_one, pow8_succ, Nat.mul_comm]
    rw [e, ih, pow8_succ, Nat.mul_comm (2 ^ (8 * n)), Nat.mod_mul]
    have hb : (u / 2 ^ (8 * 0) % 256).toUInt8.toNat = u % 256 := by
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      simp [Nat.toUInt8, UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
    rw [hb]
    omega

/-- `readLe` reads back what `Elf.le` writes. -/
theorem readLe_le (n : Nat) (v : Int) : readLe (Elf.le n v) = (v % 2 ^ (8 * n)).toNat := by
  simp only [Elf.le]
  rw [readLe_map]
  apply Nat.mod_eq_of_lt
  have h1 : (0 : Int) < 2 ^ (8 * n) := Int.pow_pos (by decide)
  have h2 := Int.emod_lt_of_pos v h1
  have h3 := Int.emod_nonneg v (by omega : (2 : Int) ^ (8 * n) ≠ 0)
  have : ((2 : Int) ^ (8 * n)) = ((2 ^ (8 * n) : Nat) : Int) := by simp
  omega

theorem div_of_lt {q P s : Nat} (hs : s < P) : (q * P + s) / P = q := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hs, Nat.zero_add]

/-- A number as its bits from `a * m` up, the `m`-digit at `a`, and the bits below `a`. -/
theorem decomp (W a m : Nat) : W = W / a / m * (a * m) + (W / a % m * a + W % a) := by
  have h1 := Nat.mod_add_div W a
  have h2 := Nat.mod_add_div (W / a) m
  generalize W / a = y at h1 h2 ⊢
  generalize y % m = f at h2 ⊢
  generalize y / m = q at h2 ⊢
  subst h2
  rw [Nat.mul_add, ← Nat.mul_assoc] at h1
  rw [Nat.mul_comm q (a * m), Nat.mul_comm a m, Nat.mul_comm f a, Nat.mul_comm m a]
  omega

theorem lowX_lt (x : Int) (n : Nat) : (x % ((2 ^ n : Nat) : Int)).toNat < 2 ^ n := by
  have h1 : (0 : Int) < ((2 ^ n : Nat) : Int) := by have := Nat.two_pow_pos n; omega
  have := Int.emod_lt_of_pos x h1
  have := Int.emod_nonneg x (by omega : ((2 ^ n : Nat) : Int) ≠ 0)
  omega

/-- The field and the bits below it are less than `a * m`. -/
theorem low_lt {X r a m : Nat} (hX : X < m) (hr : r < a) : X * a + r < a * m := by
  have : X * a + a ≤ m * a := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hX
  rw [Nat.mul_comm a]; omega

/-- `setBits` as the word's bits above the field, the field, and the bits below. -/
theorem setBits_eq (W lo n : Nat) (x : Int) :
    setBits W lo n x =
      W / 2 ^ lo / 2 ^ n * (2 ^ lo * 2 ^ n) + ((x % ((2 ^ n : Nat) : Int)).toNat * 2 ^ lo +
        W % 2 ^ lo) := by
  have d := decomp W (2 ^ lo) (2 ^ n)
  simp only [setBits]
  generalize W / 2 ^ lo / 2 ^ n * (2 ^ lo * 2 ^ n) = Q at d ⊢
  generalize W / 2 ^ lo % 2 ^ n * 2 ^ lo = F at d ⊢
  omega

/-- The field `setBits` writes. -/
theorem setBits_field (W lo n : Nat) (x : Int) :
    setBits W lo n x / 2 ^ lo % 2 ^ n = (x % ((2 ^ n : Nat) : Int)).toNat := by
  rw [setBits_eq]
  have hr := Nat.mod_lt W (Nat.two_pow_pos lo)
  have hX := lowX_lt x n
  generalize W % 2 ^ lo = r at hr ⊢
  generalize (x % ((2 ^ n : Nat) : Int)).toNat = X at hX ⊢
  generalize W / 2 ^ lo / 2 ^ n = q
  have : q * (2 ^ lo * 2 ^ n) + (X * 2 ^ lo + r) = (q * 2 ^ n + X) * 2 ^ lo + r := by
    rw [Nat.add_mul, Nat.mul_comm (2 ^ lo) (2 ^ n), ← Nat.mul_assoc, Nat.add_assoc]
  rw [this, div_of_lt hr, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hX]

/-- `setBits` keeps the bits above the field. -/
theorem setBits_above (W lo n lo' n' : Nat) (x : Int) (h : lo + n ≤ lo') :
    setBits W lo n x / 2 ^ lo' % 2 ^ n' = W / 2 ^ lo' % 2 ^ n' := by
  have hP : 2 ^ lo' = 2 ^ lo * 2 ^ n * 2 ^ (lo' - lo - n) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hr := Nat.mod_lt W (Nat.two_pow_pos lo)
  have hf := Nat.mod_lt (W / 2 ^ lo) (Nat.two_pow_pos n)
  have e1 : setBits W lo n x / (2 ^ lo * 2 ^ n) = W / 2 ^ lo / 2 ^ n := by
    rw [setBits_eq]; exact div_of_lt (low_lt (lowX_lt x n) hr)
  rw [hP, ← Nat.div_div_eq_div_mul (setBits W lo n x), ← Nat.div_div_eq_div_mul W, e1,
    Nat.div_div_eq_div_mul W (2 ^ lo) (2 ^ n)]

/-- `setBits` of a field inside a `B`-bit word stays below `2 ^ B`. -/
theorem setBits_lt {W B : Nat} (lo n : Nat) (x : Int) (hW : W < 2 ^ B) (h : lo + n ≤ B) :
    setBits W lo n x < 2 ^ B := by
  have hP : 2 ^ B = 2 ^ lo * 2 ^ n * 2 ^ (B - lo - n) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [setBits_eq, Nat.div_div_eq_div_mul]
  have hl := low_lt (lowX_lt x n) (Nat.mod_lt W (Nat.two_pow_pos lo))
  have hq : W / (2 ^ lo * 2 ^ n) < 2 ^ (B - lo - n) :=
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))).mpr
      (by rw [Nat.mul_comm, ← hP]; exact hW)
  generalize W / (2 ^ lo * 2 ^ n) = q at hq ⊢
  generalize 2 ^ lo * 2 ^ n = P at hl hP ⊢
  generalize (x % ((2 ^ n : Nat) : Int)).toNat * 2 ^ lo + W % 2 ^ lo = s at hl ⊢
  have : (q + 1) * P ≤ 2 ^ (B - lo - n) * P := Nat.mul_le_mul_right _ hq
  rw [Nat.succ_mul, Nat.mul_comm (2 ^ (B - lo - n))] at this
  omega

theorem lowX_cast (x : Int) (n : Nat) : ((x % ((2 ^ n : Nat) : Int)).toNat : Int) = x % 2 ^ n := by
  rw [Int.toNat_of_nonneg (Int.emod_nonneg x (by have := Nat.two_pow_pos n; omega))]
  simp

/-- When `packField` succeeds: the field fits the word, the value is a multiple of the scale,
and the quotient fits the field as `check` says. The patched word has the word's length, its
field holds the low `width` bits of the quotient, and its bits above the field are the word's. -/
theorem packField_ok {w : List UInt8} {v : Int} {shift lo width : Nat} {check : Overflow}
    (h0 : 0 < width) (hw : lo + width ≤ 8 * w.length) (hs : v % 2 ^ shift = 0)
    (hc : match check with
      | .signed => -2 ^ (width - 1) ≤ v / 2 ^ shift ∧ v / 2 ^ shift < 2 ^ (width - 1)
      | .unsigned => 0 ≤ v / 2 ^ shift ∧ v / 2 ^ shift < 2 ^ width
      | .truncate => True) :
    ∃ w', packField w v shift lo width check = .ok w' ∧ w'.length = w.length ∧
      (fieldBits w' lo width : Int) = v / 2 ^ shift % 2 ^ width ∧
      ∀ lo' n', lo + width ≤ lo' → fieldBits w' lo' n' = fieldBits w lo' n' := by
  have hr : readLe (Elf.le w.length (setBits (readLe w) lo width (v / 2 ^ shift))) =
      setBits (readLe w) lo width (v / 2 ^ shift) := by
    rw [readLe_le]
    have := setBits_lt lo width (v / 2 ^ shift) (readLe_lt w) hw
    have e : ((2 : Int) ^ (8 * w.length)) = ((2 ^ (8 * w.length) : Nat) : Int) := by simp
    rw [e, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt this]
  refine ⟨Elf.le w.length (setBits (readLe w) lo width (v / 2 ^ shift)), ?_, le_length _ _, ?_,
    fun lo' n' h => ?_⟩
  · cases check <;> simp_all [packField, pure, Except.pure]
  · rw [fieldBits, hr, setBits_field, lowX_cast]
  · rw [fieldBits, fieldBits, hr, setBits_above _ _ _ _ _ _ h]

/-- A kind with one field, which `apply` packs with `packField` (`hap`), writes its value. -/
theorem apply_field_ok {k : RelocKind} {w : List UInt8} {v x : Int} {shift lo width : Nat}
    {check : Overflow} (h0 : 0 < width) (hw : lo + width ≤ 8 * w.length) (hs : x % 2 ^ shift = 0)
    (hc : match check with
      | .signed => -2 ^ (width - 1) ≤ x / 2 ^ shift ∧ x / 2 ^ shift < 2 ^ (width - 1)
      | .unsigned => 0 ≤ x / 2 ^ shift ∧ x / 2 ^ shift < 2 ^ width
      | .truncate => True)
    (hap : k.apply v w = packField w x shift lo width check)
    (hf : k.fields v = [(lo, width, x / 2 ^ shift)]) :
    ∃ w', k.apply v w = .ok w' ∧ w'.length = w.length ∧ k.Writes v w' := by
  obtain ⟨w', e, hl, hb, -⟩ := packField_ok (w := w) h0 hw hs hc
  refine ⟨w', hap ▸ e, hl, fun f hm => ?_⟩
  rw [hf, List.mem_singleton] at hm
  subst hm; exact hb

/-- The page kinds' field (`ADR_PREL_PG_HI21`, `ADR_GOT_PAGE`, `TLSIE_ADR_GOTTPREL_PAGE21`,
`TLSDESC_ADR_PAGE21`) takes a page displacement in `[-2 ^ 32, 2 ^ 32)`, and holds its page
number. -/
theorem apply_page_ok {k : RelocKind}
    (hk : k = .adrPrelPgHi21 ∨ k = .adrGotPage ∨ k = .tlsieAdrGottprelPage21 ∨
      k = .tlsdescAdrPage21) {v : Int}
    (h1 : -2 ^ 32 ≤ v) (h2 : v < 2 ^ 32) (h3 : v % 4096 = 0) {w : List UInt8}
    (hw : w.length = 4) : ∃ w', k.apply v w = .ok w' ∧ w'.length = w.length ∧ k.Writes v w' := by
  obtain ⟨w1, e1, l1, b1, -⟩ := packField_ok (w := w) (v := v) (shift := 12) (lo := 29)
    (width := 2) (check := .truncate) (by decide) (by omega) (by omega) trivial
  obtain ⟨w2, e2, l2, b2, a2⟩ := packField_ok (w := w1) (v := v - v % 16384) (shift := 14)
    (lo := 5) (width := 19) (check := .signed) (by decide) (by omega) (by omega)
    (by dsimp only; omega)
  refine ⟨w2, ?_, by omega, fun f hm => ?_⟩
  · rcases hk with rfl | rfl | rfl | rfl <;>
      simp [RelocKind.apply, e1, e2, bind, Except.bind]
  · have hf : k.fields v = [(29, 2, v / 4096), (5, 19, v / 16384)] := by
      rcases hk with rfl | rfl | rfl | rfl <;> rfl
    rw [hf] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · rw [a2 29 2 (by decide)]; exact b1
    · rw [b2]; dsimp only; omega

/-- A branch field (`imm26`, `imm19`, `imm14`) takes a multiple of 4 in reach, and holds it
divided by 4. -/
theorem apply_branch_ok {k : RelocKind} {n : Nat}
    (hk : k = .call26 ∧ n = 27 ∨ k = .jump26 ∧ n = 27 ∨ k = .condbr19 ∧ n = 20 ∨
      k = .tstbr14 ∧ n = 15) {v : Int}
    (h1 : -2 ^ n ≤ v) (h2 : v < 2 ^ n) (h3 : v % 4 = 0) {w : List UInt8} (hw : w.length = 4) :
    ∃ w', k.apply v w = .ok w' ∧ w'.length = w.length ∧ k.Writes v w' := by
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact apply_field_ok (x := v) (shift := 2) (lo := 0) (width := 26) (check := .signed)
      (by decide) (by omega) (by omega) (by dsimp only; omega) rfl rfl
  · exact apply_field_ok (x := v) (shift := 2) (lo := 0) (width := 26) (check := .signed)
      (by decide) (by omega) (by omega) (by dsimp only; omega) rfl rfl
  · exact apply_field_ok (x := v) (shift := 2) (lo := 5) (width := 19) (check := .signed)
      (by decide) (by omega) (by omega) (by dsimp only; omega) rfl rfl
  · exact apply_field_ok (x := v) (shift := 2) (lo := 5) (width := 14) (check := .signed)
      (by decide) (by omega) (by omega) (by dsimp only; omega) rfl rfl

/-- `ADR_PREL_LO21`'s field takes a displacement in `[-2 ^ 20, 2 ^ 20)`, and holds it. -/
theorem apply_adr_ok {v : Int} (h1 : -2 ^ 20 ≤ v) (h2 : v < 2 ^ 20) {w : List UInt8}
    (hw : w.length = 4) :
    ∃ w', RelocKind.adrPrelLo21.apply v w = .ok w' ∧ w'.length = w.length ∧
      RelocKind.adrPrelLo21.Writes v w' := by
  obtain ⟨w1, e1, l1, b1, -⟩ := packField_ok (w := w) (v := v) (shift := 0) (lo := 29)
    (width := 2) (check := .truncate) (by decide) (by omega) (by omega) trivial
  obtain ⟨w2, e2, l2, b2, a2⟩ := packField_ok (w := w1) (v := v - v % 4) (shift := 2) (lo := 5)
    (width := 19) (check := .signed) (by decide) (by omega) (by omega) (by dsimp only; omega)
  refine ⟨w2, by simp [RelocKind.apply, e1, e2, bind, Except.bind], by omega, fun f hm => ?_⟩
  simp only [RelocKind.fields, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · rw [a2 29 2 (by decide)]; simpa using b1
  · rw [b2]; dsimp only; omega

/-- `TLSDESC_CALL` writes nothing: the marked `blr` word is unchanged, whatever the value. -/
theorem Encode.RelocKind.apply_tlsdescCall (v : Int) (w : List UInt8) :
    RelocKind.tlsdescCall.apply v w = .ok w := rfl

open Encode in
/-- **The kind-level arithmetic.** A relocation value of kind `k`, from the target `t` (`S + A`)
and the place `p`, in the kind's range (`RelocKind.InRange`), of a target aligned to the kind's
scale (`RelocKind.lo12Scale`: 2, 4 or 8 for the scaled `:lo12:` kinds and the 64-bit GOT, GOT
TP-offset and descriptor loads, 1 otherwise), is taken by the kind's field: `RelocKind.apply`
succeeds on every word of the kind's width, keeps its length, and the patched word holds the value:
each of the kind's fields holds the low bits of its part of it (`RelocKind.Writes`,
`RelocKind.fields`). A kind with no overflow check (`ABS64`, `PREL64`, the `:lo12:` kinds) writes
the low bits of the value, whatever it is; `TLSDESC_CALL` writes nothing. -/
theorem Encode.RelocKind.apply_ok (k : RelocKind) {t p : Int} (hR : k.InRange t p)
    (hAl : t % k.lo12Scale = 0) :
    ∀ w : List UInt8, w.length = k.bytes →
      ∃ w', k.apply (k.value t p) w = .ok w' ∧ w'.length = w.length ∧
        k.Writes (k.value t p) w' := by
  simp only [RelocKind.InRange] at hR
  rw [RelocKind.value_eq_bmod] at hR ⊢
  have h8 := bmod_emod_eight (k.exact t p)
  have hpg := bmod_emod_page (k.exact t p)
  generalize hv : Int.bmod (k.exact t p) (2 ^ 64) = v at hR h8 hpg ⊢
  cases k <;>
    simp only [RelocKind.Fits, RelocKind.lo12Scale, RelocKind.exact, RelocKind.pcrel,
      RelocKind.bytes, Bool.false_eq_true, ↓reduceIte] at hR hAl h8 hpg ⊢
  case call26 | jump26 | condbr19 | tstbr14 =>
    obtain ⟨h1, h2, h3⟩ := hR
    exact fun w hw => apply_branch_ok (by simp) h1 h2 h3 hw
  case adrPrelLo21 =>
    obtain ⟨h1, h2⟩ := hR
    exact fun w hw => apply_adr_ok h1 h2 hw
  case adrPrelPgHi21 | adrGotPage | tlsieAdrGottprelPage21 | tlsdescAdrPage21 =>
    obtain ⟨h1, h2⟩ := hR
    have h3 : v % 4096 = 0 := by simp only [page] at hpg; omega
    exact fun w hw => apply_page_ok (by simp) h1 h2 h3 hw
  case addAbsLo12Nc | ldst8AbsLo12Nc | tlsleAddTprelLo12Nc | tlsdescAddLo12 =>
    exact fun w hw => apply_field_ok (x := v % 4096) (shift := 0) (lo := 10) (width := 12)
      (check := .truncate) (by decide) (by omega) (by omega) trivial rfl
      (by simp [RelocKind.fields])
  case tlsleAddTprelHi12 =>
    obtain ⟨h1, h2⟩ := hR
    exact fun w hw => apply_field_ok (x := v - v % 4096) (shift := 12) (lo := 10) (width := 12)
      (check := .unsigned) (by decide) (by omega) (by omega) (by dsimp only; omega) rfl
      (by simp only [RelocKind.fields, List.cons.injEq, Prod.mk.injEq, and_true, true_and,
            Int.reducePow]
          omega)
  case ldst16AbsLo12Nc =>
    exact fun w hw => apply_field_ok (x := v % 4096) (shift := 1) (lo := 10) (width := 12)
      (check := .truncate) (by decide) (by omega) (by omega) trivial rfl rfl
  case ldst32AbsLo12Nc =>
    exact fun w hw => apply_field_ok (x := v % 4096) (shift := 2) (lo := 10) (width := 12)
      (check := .truncate) (by decide) (by omega) (by omega) trivial rfl rfl
  case ldst64AbsLo12Nc | ld64GotLo12Nc | tlsieLd64GottprelLo12Nc | tlsdescLd64Lo12 =>
    exact fun w hw => apply_field_ok (x := v % 4096) (shift := 3) (lo := 10) (width := 12)
      (check := .truncate) (by decide) (by omega) (by omega) trivial rfl rfl
  case abs64 | prel64 =>
    exact fun w hw => apply_field_ok (x := v) (shift := 0) (lo := 0) (width := 64)
      (check := .truncate) (by decide) (by omega) (by omega) trivial rfl
      (by simp [RelocKind.fields])
  case prel32 =>
    exact fun w hw => apply_field_ok (x := v) (shift := 0) (lo := 0) (width := 32)
      (check := .signed) (by decide) (by omega) (by omega) (by dsimp only; omega) rfl
      (by simp [RelocKind.fields])
  case abs32 =>
    have h1 : -2147483648 ≤ v := by omega
    have h2 : v < 4294967296 := by omega
    exact fun w hw => apply_field_ok (x := v) (shift := 0) (lo := 0) (width := 32)
      (check := .truncate) (by decide) (by omega) (by omega) trivial
      (by simp [RelocKind.apply, Encode.packWord32, h1, h2]) (by simp [RelocKind.fields])
  case tlsdescCall =>
    exact fun w _ => ⟨w, rfl, rfl, fun e he => by simp [RelocKind.fields] at he⟩

open Encode in
/-- **A fixup's arithmetic, under any symbol map.** A fixup whose lookup under `S` succeeds
(`hS`, giving `x`: the symbol's address, or its entry in its class's table), whose target
`x + A` is in its kind's range from the place (`hR`) and aligned to the kind's scale (`hAl`),
resolves to the linker's value, `RelocKind.value` (in 64-bit arithmetic), which every word of the
kind's width takes and holds (`RelocKind.apply_ok`). -/
theorem Fixup.valueWith_ok (S : RelocKind → Kraken.Label → Option Int) (f : Fixup RelocKind)
    (pc : Int) {x : Int} (hS : S f.kind f.symbol = some x)
    (hR : f.kind.InRange (x + f.addend) (pc + f.offset))
    (hAl : (x + f.addend) % f.kind.lo12Scale = 0) :
    f.valueWith S pc = .ok (f.kind.value (x + f.addend) (pc + f.offset)) ∧
      ∀ w : List UInt8, w.length = f.kind.bytes →
        ∃ w', f.kind.apply (f.kind.value (x + f.addend) (pc + f.offset)) w = .ok w' ∧
          w'.length = w.length ∧
          f.kind.Writes (f.kind.value (x + f.addend) (pc + f.offset)) w' :=
  ⟨by simp only [Fixup.valueWith, hS]; rfl, f.kind.apply_ok hR hAl⟩

/-- The GOT-indirect and descriptor kinds take no addend. -/
theorem Encode.RelocKind.addendZero_of_indirect {k : RelocKind}
    (h : k.targetClass = .gottprel ∨ k.targetClass = .tlsdesc) : k.addendZero = true := by
  cases k <;> simp_all [RelocKind.targetClass, RelocKind.addendZero]

open Encode in
/-- **The local-exec kinds, against a supplied table** (milestone 20, step 20.7). For every
link's tables `L`, `G`, `T` (thread-pointer offsets), `I` and `D`, a fixup of a local-exec kind
(`TLSLE_ADD_TPREL_HI12`, `_LO12_NC`) whose symbol's offset `T l = some o` is given, and whose
value `TPREL(S) + A = o + A` satisfies the kind's check (`hR`: in `[0, 2 ^ 24)` for `_HI12`,
nothing for `_LO12_NC`), resolves to that value, and the encoded fields are exactly its bits
(`RelocKind.Writes`). That the link model gives `T` is step 20.8's. -/
theorem Fixup.withLink_tprel_value_ok (L G T I D : Kraken.Label → Option Int)
    (f : Fixup RelocKind) (pc : Int) {o : Int} (hc : f.kind.targetClass = .tprel)
    (hT : T f.symbol = some o) (hR : f.kind.InRange (o + f.addend) (pc + f.offset)) :
    f.valueWith (VerifiedAsm.Encode.withLink L G T I D) pc =
        .ok (f.kind.value (o + f.addend) (pc + f.offset)) ∧
      ∀ w : List UInt8, w.length = f.kind.bytes →
        ∃ w', f.kind.apply (f.kind.value (o + f.addend) (pc + f.offset)) w = .ok w' ∧
          w'.length = w.length ∧
          f.kind.Writes (f.kind.value (o + f.addend) (pc + f.offset)) w' := by
  have hS : VerifiedAsm.Encode.withLink L G T I D f.kind f.symbol = some o := by
    simp only [VerifiedAsm.Encode.withLink]
    exact (show RelocInfo.targetClass f.kind = .tprel from hc) ▸ hT
  have hAl : (o + f.addend) % f.kind.lo12Scale = 0 := by
    rcases f with ⟨_, k, _, _⟩
    cases k <;> simp_all [RelocKind.targetClass, RelocKind.lo12Scale]
  exact Fixup.valueWith_ok _ f pc hS hR hAl

open Encode in
/-- **The initial-exec and descriptor kinds, against supplied tables** (milestone 20, step
20.7). For every link's tables `L`, `G`, `T`, `I` (the GOT slots holding the thread-pointer
offsets, `G(GTPREL(S))`) and `D` (the TLS descriptors, `G(GTLSDESC(S))`), a fixup of an
initial-exec or descriptor kind, with addend 0 (`hA`: these kinds take none, `addendZero`, as
the encoder's fixups have and `Fragment.check` requires), whose entry `x` its class's table gives
(`I l` or `D l`), unadjusted, and which satisfies the kind's check (`hR`: the page displacement
`Page(x) - Page(P)` in `[-2 ^ 32, 2 ^ 32)`, nothing for the `_LO12` and marker kinds; `hAl`: an
8-aligned slot or descriptor for the two `ldr` kinds) resolves to the kind's value of `x`, and
the encoded fields are exactly its bits (`RelocKind.Writes`). `TLSDESC_CALL` leaves the word
unchanged (`RelocKind.apply_tlsdescCall`). That the link model gives these tables is step
20.8's. -/
theorem Fixup.withLink_indirect_value_ok (L G T I D : Kraken.Label → Option Int)
    (f : Fixup RelocKind) (pc : Int) {x : Int}
    (hc : f.kind.targetClass = .gottprel ∨ f.kind.targetClass = .tlsdesc)
    (hA : f.kind.addendZero = true → f.addend = 0)
    (hS : VerifiedAsm.Encode.withLink L G T I D f.kind f.symbol = some x)
    (hR : f.kind.InRange x (pc + f.offset)) (hAl : x % f.kind.lo12Scale = 0) :
    f.valueWith (VerifiedAsm.Encode.withLink L G T I D) pc =
        .ok (f.kind.value x (pc + f.offset)) ∧
      ∀ w : List UInt8, w.length = f.kind.bytes →
        ∃ w', f.kind.apply (f.kind.value x (pc + f.offset)) w = .ok w' ∧
          w'.length = w.length ∧ f.kind.Writes (f.kind.value x (pc + f.offset)) w' := by
  have h0 := hA (RelocKind.addendZero_of_indirect hc)
  have := Fixup.valueWith_ok _ f pc hS (by rwa [h0, Int.add_zero]) (by rwa [h0, Int.add_zero])
  rwa [h0, Int.add_zero] at this

open Encode in
/-- **Range.** Under the small model, a fixup resolves to the value the linker computes,
`RelocKind.value` of the target and the place (the exact value, `RelocKind.exact`, in 64-bit
arithmetic: modulo `2 ^ 64`, `RelocKind.value_eq_bmod`), and the kind's field takes it: its range,
scale and alignment hold, so `RelocKind.apply` succeeds on every word of the kind's width, and
the patched word holds the value: each of the kind's fields holds the low bits of its part of it
(`RelocKind.Writes`, `RelocKind.fields`). A kind with no overflow check (`ABS64`, `PREL64`, the
`:lo12:` kinds) writes the low bits of that value, whatever it is.

**Arithmetic relative to the model.** The place `pc` and the branch targets `T` are the
caller's: the theorem says what the field holds for that place and those targets, and is not a
guarantee about the linked image's values. That they are the image's actual place and targets is
the image assumption (`AArch64Asm.Link.Relocs`), which is not formalised and is tested
empirically.

The hypotheses, per fixup: `hS`, the lookup succeeds, giving `S` (`LinkModel.relocSym`, with `T`
the branch target of a `CALL26`/`JUMP26` site; for a TLS kind, the selected definition's
`TPREL`, its initial-exec slot or its descriptor); `hG`, a kind that takes no addend has addend
0 (AAELF64's `GDAT(S)`, `G(GTPREL(S))` and `G(GTLSDESC(S))` have none; the encoder emits none
other, `Encode.encode_addendZero`); `hR`, the kind's range (`RelocKind.InRange`) of the target
`S + A` from the place (for local-exec, `TPREL(S) + A`, addend included); `hAl`, a scaled
`:lo12:` target of a `plain` kind is a multiple of its scale (a GOT slot, an initial-exec slot
or a descriptor the model aligns, whatever the thread-local object's alignment; see the module
documentation). -/
theorem Fixup.value_ok {M : Link.LinkModel} (hsm : LinkModel.SmallModel M)
    (null : Kraken.Label → Bool) (T : Kraken.Label → Int → Int → Option Int)
    (f : Fixup RelocKind) (pc : Int) {S : Int}
    (hS : M.relocSym null T f.addend (pc + f.offset) f.kind f.symbol = some S)
    (hG : f.kind.addendZero = true → f.addend = 0)
    (hR : f.kind.InRange (S + f.addend) (pc + f.offset))
    (hAl : f.kind.targetClass = .plain → (S + f.addend) % f.kind.lo12Scale = 0) :
    f.valueWith (M.relocSym null T f.addend (pc + f.offset)) pc =
        .ok (f.kind.value (S + f.addend) (pc + f.offset)) ∧
      ∀ w : List UInt8, w.length = f.kind.bytes →
        ∃ w', f.kind.apply (f.kind.value (S + f.addend) (pc + f.offset)) w = .ok w' ∧
          w'.length = w.length ∧
          f.kind.Writes (f.kind.value (S + f.addend) (pc + f.offset)) w' := by
  refine Fixup.valueWith_ok _ f pc hS hR ?_
  cases hc : f.kind.targetClass with
  | plain => exact hAl hc
  | got =>
    -- A GOT slot is 8-aligned, and a GOT kind's addend is 0.
    simp only [Link.LinkModel.relocSym, hc, Link.LinkModel.gotValue,
      Option.map_eq_some_iff] at hS
    obtain ⟨x, hx, rfl⟩ := hS
    have h8 := hsm.gotAlign _ _ hx
    cases e : f.kind <;> rw [e] at hc hG <;>
      simp_all [RelocKind.targetClass, RelocKind.addendZero, RelocKind.lo12Scale]
  | tprel =>
    -- The local-exec kinds have scale 1.
    cases e : f.kind <;> rw [e] at hc <;> simp_all [RelocKind.targetClass, RelocKind.lo12Scale]
  | gottprel =>
    -- An initial-exec slot is 8-aligned, and the kind's addend is 0.
    simp only [Link.LinkModel.relocSym, hc, Option.map_eq_some_iff] at hS
    obtain ⟨x, hx, rfl⟩ := hS
    have h8 := hsm.gottprelAlign _ _ hx
    cases e : f.kind <;> rw [e] at hc hG <;>
      simp_all [RelocKind.targetClass, RelocKind.addendZero, RelocKind.lo12Scale]
  | tlsdesc =>
    -- A descriptor is 8-aligned, and the kind's addend is 0.
    simp only [Link.LinkModel.relocSym, hc, Option.map_eq_some_iff] at hS
    obtain ⟨x, hx, rfl⟩ := hS
    have h8 := hsm.tlsdescAlign _ _ hx
    cases e : f.kind <;> rw [e] at hc hG <;>
      simp_all [RelocKind.targetClass, RelocKind.addendZero, RelocKind.lo12Scale]

/-! ## The hypotheses can hold

A concrete link model and thread in which the TLS lookups are present and every link-model
hypothesis of the TLS theorems holds: the model is well formed and small, the thread's TLS state
is well formed, and `t` has a static offset, an initial-exec slot and a descriptor. -/

namespace Link.LinkModel

/-- The thread-local definition of `sampleModel`: module 1, offset 0 in its block, `TPREL` 16
(the first byte after the 16-byte TCB). -/
def sampleDef : Link.Def := { addr := 0x20000, module := some 1, dtpoff := some 0, tpoff := some 16 }

/-- A link model with one thread-local definition `t` (`sampleDef`), its initial-exec slot at
`0x30000` and its descriptor at `0x30010`. -/
def sampleModel : Link.LinkModel where
  pre _ := false
  localDef l := if l == "t" then some sampleDef else none
  sel l := if l == "t" then some sampleDef else none
  got _ := none
  plt _ := none
  gottprel l := if l == "t" then some 0x30000 else none
  tlsdesc l := if l == "t" then some 0x30010 else none

/-- A thread of `sampleModel`: thread pointer `0x7000`, every module's block at `0x7010`. -/
def sampleThread : VerifiedAsm.Link.ThreadTls where
  tp := 0x7000
  block _ := some 0x7010

theorem sampleModel_hyps :
    sampleModel.Wf ∧ LinkModel.SmallModel sampleModel ∧ sampleThread.Wf sampleModel.toLinkCore ∧
    sampleModel.tprel "t" = some 16 ∧ sampleModel.gottprel "t" = some 0x30000 ∧
    sampleModel.tlsdesc "t" = some 0x30010 ∧
    sampleModel.tlsAddr sampleThread "t" = some (sampleThread.tp + 16) := by
  have htp : ∀ l o, sampleModel.tpoff l = some o → l = "t" ∧ o = 16 := by
    intro l o h
    by_cases e : l = "t"
    · subst e
      simp [VerifiedAsm.Link.LinkCore.tpoff, sampleModel, sampleDef,
        VerifiedAsm.Link.HasTls.tls] at h
      exact ⟨rfl, h.symm⟩
    · simp [VerifiedAsm.Link.LinkCore.tpoff, sampleModel, e] at h
  have haddr : sampleModel.tlsAddr sampleThread "t" = some (sampleThread.tp + 16) := by
    simp [VerifiedAsm.Link.LinkCore.tlsAddr, VerifiedAsm.Link.LinkCore.module,
      VerifiedAsm.Link.LinkCore.dtpoff, sampleModel, sampleThread, sampleDef,
      VerifiedAsm.Link.HasTls.tls]
  have hal : ∀ (f : Kraken.Label → Option Int64) (a : Int64), a.toInt % 8 = 0 →
      (f = fun l => if l == "t" then some a else none) → ∀ l x, f l = some x → x.toInt % 8 = 0 := by
    intro f a ha hf l x h
    subst hf
    simp only at h
    split at h
    · cases h; exact ha
    · cases h
  refine ⟨⟨fun _ _ => rfl, fun _ h => by simp [sampleModel] at h,
      fun _ h => by simp [sampleModel] at h⟩,
    ⟨fun _ _ h => by simp [sampleModel] at h, hal _ 0x30000 (by decide) rfl,
      hal _ 0x30010 (by decide) rfl⟩,
    ⟨fun l o h => by obtain ⟨rfl, rfl⟩ := htp l o h; exact haddr⟩, ?_, rfl, rfl, haddr⟩
  simp [tprel, VerifiedAsm.Link.LinkCore.tpoff, sampleModel, sampleDef,
    VerifiedAsm.Link.HasTls.tls]

end Link.LinkModel

end AArch64Asm
