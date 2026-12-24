/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Encoding.RoundTrip
import Encoding.Objdump
import X86Asm.Elf.Object

/-!
# The encoding oracle (`lake exe encoding-oracle`)

Driven by `tests/encoding-oracle.sh`, which runs GNU `as`, `nm`, `readelf` and `objdump`:

* `encoding-oracle gen MODE SEED DIR` writes
  - `DIR/cases.s`: every generated instance, printed by Kraken's AT&T printer, each after its
    own label `i_<k>`;
  - `DIR/unencodable.s`: one unencodable form per line (each must make `as` fail);
  - `DIR/unencodable-246.s`: the same for `unencodable246`, the forms GNU `as` rejects from
    2.46 on (the script checks them only with such an `as`);
  - `DIR/accepted.s`: the feature-gated, unsupported and `refused` samples (which `as` must
    accept);

  and fails (exit 1, after writing them) if the checker does not refuse every unencodable
  sample as unencodable.
* `encoding-oracle compare MODE SEED DIR` reads `as`'s output for `cases.s` (`DIR/text.bin`, the
  `.text` bytes; `DIR/syms.txt`, `nm` output; `DIR/relocs.txt`, `readelf -rW` output) and checks
  every instance:
  - the encoder must accept it (the instances are generated independently of the encoder);
  - its bytes (local labels resolved at `as`'s addresses) equal `as`'s bytes, or are a
    documented alternative (`knownAlt`: exactly the listed bytes on both sides), or else both
    decode (with our decoder) to the same instruction, branches compared by target;
  - its fixups equal `as`'s relocations (symbol, type and addend; `R_X86_64_PLT32` stands in
    for `R_X86_64_PC32` on branches to symbols without `@PLT`), at the same offsets when the
    bytes are identical;
  - fully resolved, with the external symbols placed at addresses the fields can hold (and
    values for the GOT, PLT and TLS modifiers, `oracleModifierValues`), both
    our bytes with our fixups and `as`'s bytes with its relocations decode to `normalise` of the
    instance (branch and `%rip`-relative displacements by target), which checks that each fixup
    and relocation fills the field it is meant to, whatever the encoding;
  and writes `DIR/ours.s`: our bytes as `.byte` (laid out at our own sizes) with our external
  fixups as `.reloc` directives, and `DIR/alts.txt`, the instances whose bytes differ.
* `encoding-oracle text MODE SEED DIR` reads `objdump -dr` of `as`'s object (`DIR/dis_as.txt`)
  and of `ours.s` assembled (`DIR/dis_ours.txt`): `objdump` must show every instance as exactly
  one instruction, which must match the original instance (`Encoding.checkText`: mnemonic,
  prefixes, registers, immediates, memory operands, branch targets), a branch to a local label
  must reach that label, and our bytes must disassemble to the same text and relocations as
  `as`'s (the documented alternatives to their listed texts; relocation offsets only where the
  bytes are identical).

Instances are printed with Kraken's AT&T printer, or with their explicit `Case.spelling`.
-/

open Encoding X86Asm.Encode X86Asm.Decode

def parseMode : String → Option Mode
  | "quick" => some .quick
  | "large" => some .large
  | _ => none

/-- Rename the labels (plain or with a modifier) of an expression. -/
def renameExpr (r : String → String) : ConstExpr → ConstExpr
  | .label x => .label (r x)
  | .sym m x => .sym m (r x)
  | .add a b => .add (renameExpr r a) (renameExpr r b)
  | .sub a b => .sub (renameExpr r a) (renameExpr r b)
  | e => e

/-- Replace the label `SELF` by `l` and `PREV` by `prev`: in branch targets, and in the memory
operand of a `lea` or a `mov` load. -/
def renameSelf (l : String) (i : Instr) (prev := l) : Instr :=
  let r (x : String) := if x = "SELF" then l else if x = "PREV" then prev else x
  let re := renameExpr r
  let ra (a : AddrExpr) : AddrExpr := { a with disp := re a.disp }
  match i with
  | .regular aw w (.jcc cc x) lk => .regular aw w (.jcc cc (r x)) lk
  | .regular aw w (.jrcxz x) lk => .regular aw w (.jrcxz (r x)) lk
  | .regular aw w (.jmp (.rel e) nt) lk => .regular aw w (.jmp (.rel (re e)) nt) lk
  | .regular aw w (.call (.rel e) nt) lk => .regular aw w (.call (.rel (re e)) nt) lk
  | .regular aw w (.lea d a) lk => .regular aw w (.lea d (ra a)) lk
  | .regular aw w (.mov (.reg d) (.regOrMem (.mem a))) lk =>
    .regular aw w (.mov (.reg d) (.regOrMem (.mem (ra a)))) lk
  | i => i

/-- How the oracle prints an instance: its explicit spelling, or Kraken's printer. -/
def caseText (c : Case) : String := c.spelling.getD (Kraken.X64.ATT.instr c.instr)

def oracleCases (m : Mode) (seed : Nat) : Array Case :=
  ((acceptedCases m seed).filter (·.oracle)).toArray.mapIdx fun k c =>
    { c with instr := renameSelf s!"i_{k}" c.instr (prev := s!"i_{k - 1}") }

/-- The unencodable samples (`unencodable`, `unencodable246`, and the generated high-byte/REX
conflicts, all of which go to `as`) the checker does not refuse as
unencodable: each must be refused by the checker as well as rejected by `as`. -/
def unencodableAccepted (m : Mode) (seed : Nat) : List String :=
  let all : X86Asm.FeatureSet := [.popcnt, .lzcnt, .bmi1, .cx16, .adx, .bmi2, .fma]
  (unencodable ++ unencodable246 ++ (highByteCases m seed).map ("high byte with REX", ·)).filterMap fun (d, i) =>
    match X86Asm.checkInstr all i with
    | .error (.unencodable _) => none
    | .error e => some s!"{d} ({Kraken.X64.ATT.instr i}): the checker gives {e}"
    | .ok _ => some s!"{d} ({Kraken.X64.ATT.instr i}): the checker accepts it"

/-- Writes the files; fails (1) if the checker does not refuse an unencodable sample. -/
def gen (m : Mode) (seed : Nat) (dir : System.FilePath) : IO UInt32 := do
  IO.FS.createDirAll dir
  let cases := oracleCases m seed
  let mut s := ".text\n"
  for (c, k) in cases.zipIdx do
    s := s ++ s!"i_{k}:\n\t{caseText c}\n"
  s := s ++ "i_end:\n"
  IO.FS.writeFile (dir / "cases.s") s
  let unenc := unencodable.map (·.2) ++ highByteCases m seed
  IO.FS.writeFile (dir / "unencodable.s")
    (String.join (unenc.map fun i => s!"\t{Kraken.X64.ATT.instr i}\n"))
  IO.FS.writeFile (dir / "unencodable-246.s")
    (String.join (unencodable246.map fun (_, i) => s!"\t{Kraken.X64.ATT.instr i}\n"))
  let acc := featureGated.map (·.2) ++ unsupported.map (·.2) ++ refused.map (·.2)
  IO.FS.writeFile (dir / "accepted.s")
    (".text\na:\n\tnop\nb:\n" ++ String.join (acc.map fun i => s!"\t{Kraken.X64.ATT.instr i}\n"))
  IO.println s!"encoding-oracle: {cases.size} instances, {unenc.length} + {unencodable246.length} unencodable, {acc.length} accepted-by-as samples"
  let bad := unencodableAccepted m seed
  for b in bad do IO.eprintln s!"FAIL: unencodable sample {b}"
  return if bad.isEmpty then 0 else 1

def parseHex (s : String) : Option Nat :=
  let s := if s.startsWith "0x" then (s.drop 2).toString else s
  if s.isEmpty then none else
  s.foldl (fun acc c => do
    let a ← acc
    let d ← if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
      else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10) else none
    return a * 16 + d) (some 0)

def words (s : String) : List String :=
  (s.splitOn " ").flatMap (·.splitOn "\t") |>.filter (· ≠ "")

/-- `nm` output: label name ↦ address. -/
def parseSyms (s : String) : Std.HashMap String Nat := Id.run do
  let mut m : Std.HashMap String Nat := {}
  for line in s.splitOn "\n" do
    match words line with
    | [a, _, n] => if let some v := parseHex a then m := m.insert n v
    | _ => pure ()
  return m

structure Reloc where
  offset : Nat
  type : String
  sym : String
  addend : Int
  deriving Repr

/-- `readelf -rW` output. -/
def parseRelocs (s : String) : Array Reloc := Id.run do
  let mut out := #[]
  for line in s.splitOn "\n" do
    match words line with
    | off :: _ :: ty :: _ :: sym :: sign :: add :: _ =>
      if ty.startsWith "R_X86_64" then
        if let (some o, some a) := (parseHex off, parseHex add) then
          out := out.push { offset := o, type := ty, sym, addend := if sign = "-" then -(a : Int) else a }
    | _ => pure ()
  return out

def isBranch (i : Instr) : Bool :=
  match i with
  | .regular _ _ (.jcc ..) _ | .regular _ _ (.jmp (.rel _) _) _ | .regular _ _ (.call (.rel _) _) _
  | .regular _ _ (.jrcxz _) _ => true
  | _ => false

/-- The local label a branch instance targets, if any (after `renameSelf`). -/
def localTarget (i : Instr) : Option String :=
  let lbl (x : String) := if x.startsWith "i_" then some x else none
  match i with
  | .regular _ _ (.jcc _ x) _ | .regular _ _ (.jrcxz x) _ => lbl x
  | .regular _ _ (.jmp (.rel (.sub (.label x) .after_current_instruction)) _) _
  | .regular _ _ (.call (.rel (.sub (.label x) .after_current_instruction)) _) _ => lbl x
  | _ => none

/-- A documented alternative encoding: our bytes, GNU `as`'s, and how `objdump` shows each. -/
structure KnownAlt where
  ours : List UInt8
  theirs : List UInt8
  oursText : String
  theirsText : String

/-- `xchg` of the accumulator with itself at 16 or 64 bits: we emit `87 /r`, GNU `as` emits
`66 90`/`90` (which the SDM documents as `nop`). -/
def knownAlt (i : Instr) : Option KnownAlt :=
  match i with
  | .regular _ .W16 (.xchg (.reg (.low .rax _)) (.low .rax _)) false =>
    some ⟨[0x66, 0x87, 0xC0], [0x66, 0x90], "xchg %ax,%ax", "xchg %ax,%ax"⟩
  | .regular _ .W64 (.xchg (.reg (.low .rax _)) (.low .rax _)) false =>
    some ⟨[0x48, 0x87, 0xC0], [0x90], "xchg %rax,%rax", "nop"⟩
  | _ => none

/-- Whether an instance's `%rip`-relative operand names a target (`sym - .`) rather than a
constant displacement. Only then is its target the same in encodings of different lengths. -/
def ripTargeted (i : Instr) : Bool :=
  match lower i with
  | .ok n => n.args.any fun
    | .mem m => m.base = some .rip && !(m.disp matches .const _)
    | _ => false
  | .error _ => false

/-- Branch displacements, and with `rip` `%rip`-relative ones, replaced by their targets, for an
instruction at `start` of `len` bytes, so that encodings of different lengths of the same
instruction (a short and a near branch, or two forms with a `%rip`-relative operand naming a
symbol) compare equal. -/
def withTargets (start len : Int) (n : NormInstr Int) (rip := true) : NormInstr Int :=
  match n.mnem, n.args with
  | .jcc _, [.imm d] | .jmp, [.imm d] | .call, [.imm d] | .jrcxz, [.imm d] =>
    { n with args := [.imm (start + len + d)] }
  | _, args => { n with args := args.map fun
    | .mem m =>
      if rip && m.base = some .rip then .mem { m with disp := start + len + m.disp } else .mem m
    | a => a }

/-- The kind of an ELF relocation type. GNU `as` emits `R_X86_64_PLT32` both for `sym@PLT` and
for a plain branch to `sym` (where we emit `R_X86_64_PC32`, the same value for a symbol that
binds locally): `plt` says which (whether the instance names a `@PLT` symbol). -/
def relocKindOfElf (plt : Bool) : String → Option RelocKind
  | "R_X86_64_8" => some .abs8 | "R_X86_64_16" => some .abs16 | "R_X86_64_32" => some .abs32
  | "R_X86_64_32S" => some .abs32s | "R_X86_64_64" => some .abs64 | "R_X86_64_PC8" => some .pc8
  | "R_X86_64_PC16" => some .pc16 | "R_X86_64_PC32" => some .pc32
  | "R_X86_64_PLT32" => some (if plt then .plt32 else .pc32)
  | "R_X86_64_PC64" => some .pc64 | "R_X86_64_GOTPCREL" => some .gotpcrel
  | "R_X86_64_GOTPCRELX" => some .gotpcrelx | "R_X86_64_REX_GOTPCRELX" => some .rexGotpcrelx
  | "R_X86_64_GOTTPOFF" => some .gottpoff | "R_X86_64_TLSGD" => some .tlsgd
  | "R_X86_64_TLSLD" => some .tlsld | "R_X86_64_TPOFF32" => some .tpoff32
  | "R_X86_64_TPOFF64" => some .tpoff64 | "R_X86_64_DTPOFF32" => some .dtpoff32
  | "R_X86_64_DTPOFF64" => some .dtpoff64 | _ => none

/-- The ADX and BMI2 forms, the legacy SSE operations (packed and scalar) and conversions, the
FMA3 scalar forms and the `moffs32` moves (`Encode.moffs32`, issue #57) must match GNU `as`'s
bytes exactly, with no decoded-equal fallback, unless the object writer refuses them as a
documented length difference (`asLengthDiffers`). -/
def exactRequired (i : Instr) : Bool :=
  let family := match lower i with
    | .ok n => match n.mnem, n.args with
      | .adx _, _ | .mulx, _ | .rorx, _ | .shiftx _, _ => true
      | .sseOp _, _ | .cvtsi2ss, _ | .cvtsi2sd, _ | .cvttss2si, _ | .cvttsd2si, _ => true
      | .fma .., _ => true
      | .mov, [.reg d, .mem m] | .mov, [.mem m, .reg d] => X86Asm.Encode.moffs32 n.addr (isAcc d) m
      | _, _ => false
    | .error _ => false
  family && (X86Asm.Elf.asLengthDiffers i).isNone

/-- Whether an instance names a symbol with a relocation modifier `md`. -/
def usesModifier (md : SymModifier) (i : Instr) : Bool :=
  match lower i with
  | .ok n => n.args.any fun
    | .imm (.sym _ _ _ (some m)) | .mem { disp := .sym _ _ _ (some m), .. } => m == md
    | _ => false
  | .error _ => false

/-- Values for the relocation modifiers, for an instance at `start`: GOT slots and PLT entries
near the instance (within reach of a 32-bit PC-relative field), and thread-pointer and
module offsets (negative for `@tpoff`, as in the local-exec model). `far@PLT` is `2^63` bytes
away, where a branch to `far@PLT-2^63` reaches. `i_k@PLT`, of a label in the same section, is
the label itself at `L` (GNU `as` resolves it so, with no relocation). -/
def oracleModifierValues (L : Kraken.Label → Option Int) (start : Int) :
    SymModifier → Kraken.Label → Option Int
  | .got, s => some (start + 0x1000 + (if s = "ext" then 0 else 8))
  | .plt, s =>
    if s.startsWith "i_" then L s
    else some (if s = "far" then start + 2 ^ 63 else start - 0x2000 + (if s = "ext" then 0 else 16))
  | .gottpoff, _ => some (start + 0x3008)
  | .tlsgd, _ => some (start - 0x4010)
  | .tlsld, _ => some (start + 0x5020)
  | .tpoff, _ => some (-0x1238)
  | .dtpoff, _ => some 0x4320

def byteDirective (bs : List UInt8) : String :=
  "\t.byte " ++ ",".intercalate (bs.map fun b => toString b.toNat) ++ "\n"

/-- Compare every instance with GNU `as`'s bytes and relocations, and write `DIR/ours.s`: our
bytes (local labels resolved at our own layout) with our external fixups as `.reloc`
directives, for the `objdump` comparison of `text`. -/
def compare (m : Mode) (seed : Nat) (dir : System.FilePath) : IO UInt32 := do
  let text ← IO.FS.readBinFile (dir / "text.bin")
  let syms := parseSyms (← IO.FS.readFile (dir / "syms.txt"))
  let relocs := (parseRelocs (← IO.FS.readFile (dir / "relocs.txt"))).qsort (·.offset < ·.offset)
  let cases := oracleCases m seed
  let L : Kraken.Label → Option Int := fun s => (syms.get? s).map (Int.ofNat)
  let frags := cases.map fun c => encode c.instr c.bs c.movabs
  -- Our own layout, for `ours.s`.
  let ourAddrs : Array Nat := (frags.foldl (fun (acc : Array Nat × Nat) f =>
    (acc.1.push acc.2, acc.2 + match f with | .ok f => f.bytes.length | .error _ => 0)) (#[], 0)).1
  let ourL : Kraken.Label → Option Int := fun s =>
    if s.startsWith "i_" then ((s.drop 2).toString.toNat?.bind (ourAddrs[·]?)).map Int.ofNat else none
  let mut ours_s := ".text\n"
  let mut failures : Array String := #[]
  let mut alts := 0
  let mut exact := 0
  let mut ri := 0
  let mut altIdx : Array Nat := #[]
  for (c, k) in cases.zipIdx do
    let att := caseText c
    let fail (msg : String) := s!"[{k}] {att}: {msg}"
    let some start := syms.get? s!"i_{k}" | failures := failures.push (fail "no label"); continue
    let some stop := syms.get? (if k + 1 = cases.size then "i_end" else s!"i_{k+1}")
      | failures := failures.push (fail "no next label"); continue
    let asBytes := (text.extract start stop).data.toList
    -- The relocations in [start, stop), walking the sorted array once.
    while h : ri < relocs.size do
      if relocs[ri].offset < start then
        failures := failures.push (fail s!"a relocation before the instance: {repr relocs[ri]}")
        ri := ri + 1
      else break
    let mut asRel : List Reloc := []
    while h : ri < relocs.size do
      if relocs[ri].offset < stop then
        asRel := asRel ++ [{ relocs[ri] with offset := relocs[ri].offset - start }]
        ri := ri + 1
      else break
    match frags[k]! with
    | .error e => failures := failures.push (fail s!"encode failed: {e}")
    | .ok f =>
      -- Resolve the fixups `as` resolved itself (plain and `@PLT` references to labels it
      -- defined, all in `.text`); the others must match its relocations. The other modifiers
      -- keep their relocation even against a defined symbol (`movq i_0@GOTPCREL(%rip), %rax`
      -- gets `REX_GOTPCRELX i_0-4`).
      let asResolved (x : Fixup) : Bool :=
        (syms.get? x.symbol).isSome && (x.kind.modifier?.isNone || x.kind == .plt32)
      let local_ := f.fixups.filter asResolved
      let extern := f.fixups.filter (!asResolved ·)
      match ({ f with fixups := local_ } : Fragment).resolve L start (oracleModifierValues L start),
          ({ f with fixups := local_ } : Fragment).resolve ourL (ourAddrs[k]!)
            (oracleModifierValues ourL (ourAddrs[k]!)) with
      | .error e, _ | _, .error e => failures := failures.push (fail s!"resolve failed: {e}")
      | .ok ours, .ok oursHere =>
        ours_s := ours_s ++ s!"i_{k}:\n" ++ byteDirective oursHere ++ String.join (extern.map fun x =>
          s!"\t.reloc i_{k}+{x.offset}, {x.kind.elfName}, {x.symbol}{if x.addend < 0 then "" else "+"}{x.addend}\n")
        let decAs := decodeList asBytes
        let decOurs := decodeList ours
        -- Relocations: same symbols and kinds; same addends, measured from the field's end.
        let plt := usesModifier .plt c.instr
        let key (len off : Nat) (sym ty : String) (add : Int) :=
          let pcrel := ((relocKindOfElf plt ty).map RelocKind.pcrel).getD false
          (sym, (if ty = "R_X86_64_PLT32" && !plt then "R_X86_64_PC32" else ty),
           if pcrel then add + (len - off : Nat) else add)
        let oursKeys := extern.map fun x => key ours.length x.offset x.symbol x.kind.elfName x.addend
        let asKeys := asRel.map fun r => key asBytes.length r.offset r.sym r.type r.addend
        let pltOk := asRel.all fun r => r.type ≠ "R_X86_64_PLT32" || isBranch c.instr || plt
        let sameOffsets := extern.map (·.offset) == asRel.map (·.offset)
        let known := knownAlt c.instr
        let rip := ripTargeted c.instr
        if oursKeys != asKeys || !pltOk then
          failures := failures.push (fail s!"relocations differ: ours {repr extern} as {repr asRel}")
        else if let some ka := known then
          if ours == ka.ours && asBytes == ka.theirs then alts := alts + 1; altIdx := altIdx.push k
          else failures := failures.push (fail s!"want the documented alternative [{hex ka.ours}] vs [{hex ka.theirs}], got [{hex ours}] vs [{hex asBytes}]")
        else if ours == asBytes then
          if !sameOffsets then failures := failures.push (fail "relocation offsets differ")
          else exact := exact + 1
        else if exactRequired c.instr then
          failures := failures.push (fail s!"bytes differ (byte identity required): ours [{hex ours}] as [{hex asBytes}]")
        else if !extern.isEmpty then
          -- Different bytes with unresolved fields: the resolved check below compares them.
          alts := alts + 1; altIdx := altIdx.push k
        else
          match decAs, decOurs with
          | .ok (a, la), .ok (b, lb) =>
            if withTargets start la a rip == withTargets start lb b rip && la == asBytes.length &&
                lb == ours.length then
              alts := alts + 1; altIdx := altIdx.push k
            else failures := failures.push (fail s!"bytes differ: ours [{hex ours}] as [{hex asBytes}]; decoded {repr b} vs {repr a}")
          | _, _ => failures := failures.push (fail s!"bytes differ: ours [{hex ours}] as [{hex asBytes}] (as's bytes don't decode)")
        -- Fully resolved, with the external symbols placed (far away and nearby, as the field
        -- ranges need): both byte sequences, each with its own fixups or relocations, decode
        -- to `normalise` (branches compared by target). This checks every relocation's offset
        -- against the field it is meant to fill, in each encoding.
        let asFixups := asRel.filterMap fun r =>
          (relocKindOfElf plt r.type).map fun kind => { offset := r.offset, kind, symbol := r.sym, addend := r.addend }
        if asFixups.length ≠ asRel.length then
          failures := failures.push (fail s!"unknown relocation types in {repr asRel}")
        let placements : List (Kraken.Label → Option Int) :=
          [fun s => if s = "ext2" then some 0x60 else some 0x40,
           fun s => if s = "ext2" then some (start + 0x50) else some (start + 0x40)]
        let mut resolved := false
        let R := oracleModifierValues L start
        for P in placements do
          let L' : Kraken.Label → Option Int := fun s => (L s).orElse fun _ => P s
          match f.resolve L' start R, ({ bytes := asBytes, fixups := asFixups } : Fragment).resolve L' start R with
          | .ok o, .ok t =>
            resolved := true
            match normalise L' start c.instr c.bs c.movabs R, decodeList o, decodeList t with
            | .ok n, .ok (d, ld), .ok (e, le) =>
              let want := withTargets start f.size n rip
              unless withTargets start ld d rip == want && ld == o.length do
                failures := failures.push (fail s!"our resolved bytes [{hex o}] decode to {repr d}, want {repr n}")
              unless known.isSome || (withTargets start le e rip == want && le == t.length) do
                failures := failures.push (fail s!"as's resolved bytes [{hex t}] decode to {repr e}, want {repr n}")
            | .error e, _, _ => failures := failures.push (fail s!"normalise failed: {e}")
            | _, .error e, _ => failures := failures.push (fail s!"our resolved bytes [{hex o}] don't decode: {e}")
            | _, _, .error e => failures := failures.push (fail s!"as's resolved bytes [{hex t}] don't decode: {e}")
          | .error _, .error _ => pure ()
          | .ok _, .error e => failures := failures.push (fail s!"as's relocations don't resolve where ours do: {e}")
          | .error e, .ok _ => failures := failures.push (fail s!"our fixups don't resolve where as's do: {e}")
        unless resolved do failures := failures.push (fail "no symbol placement resolves the fixups")
  if ri < relocs.size then failures := failures.push s!"{relocs.size - ri} relocations after the last instance"
  IO.FS.writeFile (dir / "ours.s") (ours_s ++ "i_end:\n")
  IO.FS.writeFile (dir / "alts.txt") (String.join (altIdx.toList.map (s!"{·}\n")))
  for f in failures.toList.take 50 do IO.eprintln s!"FAIL {f}"
  IO.println s!"encoding-oracle: {cases.size} instances: {exact} identical, {alts} alternative encodings, {failures.size} failures"
  return if failures.isEmpty then 0 else 1

/-- One instance in `objdump -drz --no-show-raw-insn -w` output: its label, address, and its
instructions (text, normalised) with their relocations (offset from the label, type, target). -/
structure DisInstance where
  label : String
  addr : Nat
  insns : Array String := #[]
  /-- The instructions' text as printed (comments included). -/
  raw : Array String := #[]
  relocs : Array (Nat × String × String) := #[]

/-- Normalise `objdump`'s text of one instruction: drop the `#` comment, collapse spaces, and
drop a branch target (`addr <label+off>`, which depends on the layout; `checkText` checks the
target against the instance). -/
def normInsnText (s : String) : String :=
  let s := (s.splitOn "#").headD ""
  let ws := (s.splitOn " ").filter (· ≠ "")
  let rec go : List String → List String
    | w :: v :: rest =>
      if v.startsWith "<" && w.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then go rest
      else w :: go (v :: rest)
    | ws => ws
  " ".intercalate (go ws)

/-- The relocations of `objdump -w` text after the instruction, `off: TYPE` and `target` fields,
with offsets relative to the instruction at `insnAddr`. -/
def relocPairs (insnAddr : Nat) : List String → List (Nat × String × String)
  | r :: t :: rest =>
    match r.trimAscii.toString.splitOn ": " with
    | [o, ty] =>
      let ty := if ty = "R_X86_64_PLT32" then "R_X86_64_PC32" else ty
      ((parseHex o).getD 0 - insnAddr, ty, t) :: relocPairs insnAddr rest
    | _ => relocPairs insnAddr rest
  | _ => []

/-- Parse `objdump -drz --no-show-raw-insn -w` output, line by line. With `-w`, the first
relocation of an instruction follows its text on the same line, and each further one is on a
continuation line of its own (a tab, `off: TYPE`, a tab and the target), which belongs to the
last instruction. -/
def parseObjdump (path : System.FilePath) : IO (Array DisInstance) := do
  let h ← IO.FS.Handle.mk path .read
  let mut out : Array DisInstance := #[]
  let mut cur : Option DisInstance := none
  -- The address of the last instruction.
  let mut insnAddr : Nat := 0
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    let line : String := line.trimAsciiEnd.toString
    -- `0000000000000005 <i_1>:`
    if line.endsWith ">:" then
      if let some c := cur then out := out.push c
      match line.splitOn " <" with
      | [a, l] => cur := (parseHex a).map fun addr => { label := (l.dropEnd 2).toString, addr }
      | _ => cur := none
    else if let some c := cur then
      match line.splitOn "\t" with
      | a :: txt :: rels =>
        if a.trimAscii.isEmpty then
          -- A continuation line: another relocation of the last instruction.
          if !c.insns.isEmpty then
            cur := some { c with relocs := c.relocs ++ (relocPairs insnAddr (txt :: rels)).toArray }
        else if let some addr := parseHex (a.trimAscii.toString.dropEnd 1).toString then
          insnAddr := addr
          cur := some { c with insns := c.insns.push (normInsnText txt), raw := c.raw.push txt,
                               relocs := c.relocs ++ (relocPairs addr rels).toArray }
      | _ => pure ()
  if let some c := cur then out := out.push c
  return out

/-- Whether a `%rip`-relative operand of the instance names a local label `i_k` (plainly or with
`@PLT`), which `as` resolves: `objdump` then prints a displacement that depends on the layout,
which differs between `as`'s object and ours wherever an earlier instance has another length. -/
def localRip (i : Instr) : Bool :=
  match lower i with
  | .ok n => n.args.any fun
    | .mem { base := some .rip, disp := .sym s _ _ none, .. }
    | .mem { base := some .rip, disp := .sym s _ _ (some .plt), .. } => s.startsWith "i_"
    | _ => false
  | .error _ => false

/-- The arguments of `lower i` whose value comes from a relocation (their values are checked
through it): a symbol other than a local label `i_k`, or any symbol with a modifier other than
`@PLT` (which keeps its relocation even against a label `as` defined; `as` resolves `i_k@PLT`);
and those symbols. -/
def externArgs (i : Instr) : List Bool × List String :=
  let ext (v : Value) : Option String := match v with
    | .sym s _ _ none | .sym s _ _ (some .plt) => if s.startsWith "i_" then none else some s
    | .sym s _ _ (some _) => some s
    | .const _ => none
  match lower i with
  | .ok n =>
    let es := n.args.map fun
      | .imm v => ext v
      | .mem m => ext m.disp
      | _ => none
    (es.map Option.isSome, es.filterMap id)
  | .error _ => ([], [])

/-- The text path: `objdump -dr` of `as`'s object (`DIR/dis_as.txt`) and of ours
(`DIR/dis_ours.txt`, from `ours.s`). For every instance, `objdump` must show one instruction in
each, which must match the original instance (`checkText`: mnemonic, prefixes, registers,
immediates, memory operands, branch targets; `as`'s object is not checked for the documented
alternatives, where `as` emits a different instruction). Where the bytes are identical, our
disassembly must equal `as`'s; for the documented alternatives, the listed texts; relocations must be the same, at the same offsets unless
the encodings differ (`DIR/alts.txt`), where each is checked at its own field by `compare`. -/
def textCheck (m : Mode) (seed : Nat) (dir : System.FilePath) : IO UInt32 := do
  let cases := oracleCases m seed
  let dAs ← parseObjdump (dir / "dis_as.txt")
  let dOurs ← parseObjdump (dir / "dis_ours.txt")
  let altSet : Std.HashSet Nat := ((← IO.FS.readFile (dir / "alts.txt")).splitOn "\n").foldl
    (fun acc l => match l.toNat? with | some k => acc.insert k | none => acc) {}
  -- Each instance with its length (to the next instance).
  let index (ds : Array DisInstance) : Std.HashMap String (DisInstance × Option Nat) :=
    (ds.zipIdx.foldl (fun acc (d, j) =>
      acc.insert d.label (d, ds[j + 1]?.map (·.addr - d.addr))) {})
  let iAs := index dAs
  let iOurs := index dOurs
  let addrsOf (ix : Std.HashMap String (DisInstance × Option Nat)) : Kraken.Label → Option Int :=
    fun s => match ix.get? s with
      | some (d, _) => some d.addr
      | none => if s.startsWith "i_" then none else some 0
  let LAs := addrsOf iAs
  let LOurs := addrsOf iOurs
  let mut failures : Array String := #[]
  for (c, k) in cases.zipIdx do
    let att := caseText c
    let fail (msg : String) := s!"[{k}] {att}: {msg}"
    match iAs.get? s!"i_{k}", iOurs.get? s!"i_{k}", encode c.instr c.bs c.movabs with
    | some (a, aLen), some (o, oLen), .ok f =>
      if a.insns.size ≠ 1 || o.insns.size ≠ 1 then
        failures := failures.push (fail s!"objdump shows {a.insns.size} (as) and {o.insns.size} (ours) instructions: {a.insns} / {o.insns}")
      else if (a.insns[0]!.splitOn "(bad)").length > 1 || (o.insns[0]!.splitOn "(bad)").length > 1 then
        failures := failures.push (fail s!"objdump can't decode: {a.insns} / {o.insns}")
      else
        if let some t := localTarget c.instr then
          unless a.raw[0]!.endsWith s!"<{t}>" do
            failures := failures.push (fail s!"as's branch reaches {a.raw[0]!}, want <{t}>")
        -- Against the original instance.
        let (symbolic, syms) := externArgs c.instr
        let check (d : DisInstance) (len : Option Nat) (L : Kraken.Label → Option Int) (who : String) :
            Option String :=
          match normalise L d.addr c.instr c.bs c.movabs (oracleModifierValues L d.addr) with
          | .error e => some s!"normalise failed: {e}"
          | .ok n =>
            match checkText d.raw[0]! n symbolic (d.relocs.toList.map (·.2.2)) syms d.addr
                (len.getD f.size) f.size (ripTargeted c.instr) with
            | .ok () => none
            | .error e => some s!"objdump of {who} '{d.raw[0]!}': {e}"
        let known := knownAlt c.instr
        if known.isNone then
          if let some e := check a aLen LAs "as's object" then failures := failures.push (fail e)
        if let some e := check o oLen LOurs "our bytes" then failures := failures.push (fail e)
        -- Against each other.
        match known with
        | some ka =>
          unless o.insns[0]! = ka.oursText && a.insns[0]! = ka.theirsText do
            failures := failures.push (fail s!"objdump shows '{o.insns[0]!}' / '{a.insns[0]!}', want '{ka.oursText}' / '{ka.theirsText}'")
        | none =>
          -- An alternative encoding may print differently (`shl $1` for `C1 /4 01`, `shl` for
          -- `D1 /4`), and so may a `%rip` displacement to a local label (`localRip`); both texts
          -- have been checked against the instance above.
          unless altSet.contains k || localRip c.instr || o.insns == a.insns do
            failures := failures.push (fail s!"objdump shows '{o.insns[0]!}' for ours, '{a.insns[0]!}' for as")
          -- For an alternative encoding the field may move and a PC-relative addend change with
          -- it (`compare` checks each at its own field); compare types and symbols.
          let relocKey (r : Nat × String × String) : Nat × String × String :=
            if altSet.contains k then
              (0, r.2.1, String.ofList (r.2.2.toList.takeWhile fun c => c ≠ '+' && c ≠ '-'))
            else r
          unless o.relocs.map relocKey == a.relocs.map relocKey do
            failures := failures.push (fail s!"objdump shows relocations {o.relocs} for ours, {a.relocs} for as")
    | _, _, .error e => failures := failures.push (fail s!"encode failed: {e}")
    | _, _, _ => failures := failures.push (fail "missing from objdump's output")
  for f in failures.toList.take 50 do IO.eprintln s!"FAIL {f}"
  IO.println s!"encoding-oracle: objdump agrees on {cases.size - failures.size} of {cases.size} instances, {failures.size} failures"
  return if failures.isEmpty then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["gen", m, seed, dir] =>
    match parseMode m, seed.toNat? with
    | some m, some seed => gen m seed dir
    | _, _ => IO.eprintln "bad mode or seed"; return 2
  | ["compare", m, seed, dir] =>
    match parseMode m, seed.toNat? with
    | some m, some seed => compare m seed dir
    | _, _ => IO.eprintln "bad mode or seed"; return 2
  | ["text", m, seed, dir] =>
    match parseMode m, seed.toNat? with
    | some m, some seed => textCheck m seed dir
    | _, _ => IO.eprintln "bad mode or seed"; return 2
  | _ =>
    IO.eprintln "usage: encoding-oracle (gen|compare|text) (quick|large) SEED DIR"
    return 2
