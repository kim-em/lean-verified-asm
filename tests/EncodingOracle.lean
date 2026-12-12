/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
import Encoding.RoundTrip

/-!
# The encoding oracle (`lake exe encoding-oracle`)

Driven by `tests/encoding-oracle.sh`, which runs GNU `as`, `nm`, `readelf` and `objdump`:

* `encoding-oracle gen MODE SEED DIR` writes
  - `DIR/cases.s`: every generated instance, printed by Kraken's AT&T printer, each after its
    own label `i_<k>`;
  - `DIR/unencodable.s`: one unencodable form per line (each must make `as` fail);
  - `DIR/accepted.s`: the feature-gated and unsupported samples (which `as` must accept).
* `encoding-oracle compare MODE SEED DIR` reads `as`'s output for `cases.s` (`DIR/text.bin`, the
  `.text` bytes; `DIR/syms.txt`, `nm` output; `DIR/relocs.txt`, `readelf -rW` output) and checks
  every instance:
  - the encoder's bytes (local labels resolved at `as`'s addresses) equal `as`'s bytes, or are
    a documented alternative: then both must decode (with our decoder) to the same instruction,
    and `DIR/alts.txt` lists them for the script to compare with `objdump -d` too;
  - its fixups equal `as`'s relocations (symbol, type and addend; `R_X86_64_PLT32` stands in
    for `R_X86_64_PC32` on branches);
  - `as`'s bytes decode, and, when every symbol is resolved, to `normalise` of the instance.
-/

open Encoding LeanX86Asm.Encode LeanX86Asm.Decode

def parseMode : String → Option Mode
  | "quick" => some .quick
  | "large" => some .large
  | _ => none

/-- Replace the label `SELF` by `l`. -/
def renameSelf (l : String) (i : Instr) : Instr :=
  let r (x : String) := if x = "SELF" then l else x
  let re : ConstExpr → ConstExpr
    | .sub (.label x) .after_current_instruction => .sub (.label (r x)) .after_current_instruction
    | e => e
  match i with
  | .regular aw w (.jcc cc x) lk => .regular aw w (.jcc cc (r x)) lk
  | .regular aw w (.jrcxz x) lk => .regular aw w (.jrcxz (r x)) lk
  | .regular aw w (.jmp (.rel e)) lk => .regular aw w (.jmp (.rel (re e))) lk
  | .regular aw w (.call (.rel e)) lk => .regular aw w (.call (.rel (re e))) lk
  | i => i

def oracleCases (m : Mode) (seed : Nat) : Array Case :=
  ((acceptedCases m seed).filter (·.oracle)).toArray.mapIdx fun k c =>
    { c with instr := renameSelf s!"i_{k}" c.instr }

def gen (m : Mode) (seed : Nat) (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let cases := oracleCases m seed
  let mut s := ".text\n"
  for (c, k) in cases.zipIdx do
    s := s ++ s!"i_{k}:\n\t{Kraken.X64.ATT.instr c.instr}\n"
  s := s ++ "i_end:\n"
  IO.FS.writeFile (dir / "cases.s") s
  let unenc := unencodable.map (·.2) ++ highByteCases m seed
  IO.FS.writeFile (dir / "unencodable.s")
    (String.join (unenc.map fun i => s!"\t{Kraken.X64.ATT.instr i}\n"))
  let acc := featureGated.map (·.2) ++ unsupported.map (·.2)
  IO.FS.writeFile (dir / "accepted.s")
    (".text\na:\n\tnop\nb:\n" ++ String.join (acc.map fun i => s!"\t{Kraken.X64.ATT.instr i}\n"))
  IO.println s!"encoding-oracle: {cases.size} instances, {unenc.length} unencodable, {acc.length} accepted-by-as samples"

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
  | .regular _ _ (.jcc ..) _ | .regular _ _ (.jmp (.rel _)) _ | .regular _ _ (.call (.rel _)) _
  | .regular _ _ (.jrcxz _) _ => true
  | _ => false

/-- `xchg` of the accumulator with itself at 16 or 64 bits: we emit `87 /r`, GNU `as` emits
`66 90`/`90` (which the SDM documents as `nop`). -/
def accSelfXchg (i : Instr) : Option (List UInt8) :=
  match i with
  | .regular _ .W16 (.xchg (.reg (.low .rax _)) (.low .rax _)) false => some [0x66, 0x90]
  | .regular _ .W64 (.xchg (.reg (.low .rax _)) (.low .rax _)) false => some [0x90]
  | _ => none

def compare (m : Mode) (seed : Nat) (dir : System.FilePath) : IO UInt32 := do
  let text ← IO.FS.readBinFile (dir / "text.bin")
  let syms := parseSyms (← IO.FS.readFile (dir / "syms.txt"))
  let relocs := parseRelocs (← IO.FS.readFile (dir / "relocs.txt"))
  let cases := oracleCases m seed
  let L : Kraken.Label → Option Int := fun s => (syms.get? s).map (Int.ofNat)
  let mut failures : Array String := #[]
  let mut alts : Array String := #[]
  let mut exact := 0
  for (c, k) in cases.zipIdx do
    let att := Kraken.X64.ATT.instr c.instr
    let fail (msg : String) := s!"[{k}] {att}: {msg}"
    let some start := syms.get? s!"i_{k}" | failures := failures.push (fail "no label"); continue
    let some stop := syms.get? (if k + 1 = cases.size then "i_end" else s!"i_{k+1}")
      | failures := failures.push (fail "no next label"); continue
    let asBytes := (text.extract start stop).data.toList
    let asRel := (relocs.filter fun r => start ≤ r.offset ∧ r.offset < stop).toList.map
      fun r => { r with offset := r.offset - start }
    match encode c.instr c.bs with
    | .error e => failures := failures.push (fail s!"encode failed: {e}")
    | .ok f =>
      -- Resolve fixups on labels `as` defined; the others must match its relocations.
      let local_ := f.fixups.filter fun x => (syms.get? x.symbol).isSome
      let extern := f.fixups.filter fun x => (syms.get? x.symbol).isNone
      match ({ f with fixups := local_ } : Fragment).resolve L start with
      | .error e => failures := failures.push (fail s!"resolve failed: {e}")
      | .ok ours =>
        let decAs := decodeList asBytes
        let decOurs := decodeList ours
        -- Relocations: same symbols and kinds; same addends, measured from the field's end.
        let key (len off : Nat) (sym ty : String) (add : Int) :=
          (sym, (if ty = "R_X86_64_PLT32" then "R_X86_64_PC32" else ty),
           if ty.startsWith "R_X86_64_PC" || ty = "R_X86_64_PLT32" then add + (len - off : Nat) else add)
        let oursKeys := extern.map fun x => key ours.length x.offset x.symbol x.kind.elfName x.addend
        let asKeys := asRel.map fun r => key asBytes.length r.offset r.sym r.type r.addend
        let pltOk := asRel.all fun r => r.type ≠ "R_X86_64_PLT32" || isBranch c.instr
        let sameOffsets := extern.map (·.offset) == asRel.map (·.offset)
        if oursKeys != asKeys || !pltOk then
          failures := failures.push (fail s!"relocations differ: ours {repr extern} as {repr asRel}")
        else if ours == asBytes then
          if !sameOffsets then failures := failures.push (fail "relocation offsets differ")
          else exact := exact + 1
        else if accSelfXchg c.instr == some asBytes then
          alts := alts.push s!"{k}\t{hex ours}\t{hex asBytes}\t{att}\tknown"
        else
          match decAs, decOurs with
          | .ok (a, la), .ok (b, lb) =>
            if a == b && la == asBytes.length && lb == ours.length then
              alts := alts.push s!"{k}\t{hex ours}\t{hex asBytes}\t{att}\tdecode"
            else failures := failures.push (fail s!"bytes differ: ours [{hex ours}] as [{hex asBytes}]; decoded {repr b} vs {repr a}")
          | _, _ => failures := failures.push (fail s!"bytes differ: ours [{hex ours}] as [{hex asBytes}] (as's bytes don't decode)")
        -- The decoder on `as`'s bytes, against the normaliser.
        if extern.isEmpty && accSelfXchg c.instr == none then
          match decAs, normalise L start c.instr c.bs with
          | .ok (d, len), .ok n =>
            unless d == n && len == asBytes.length do
              failures := failures.push (fail s!"as's bytes [{hex asBytes}] decode to {repr d}, expected {repr n}")
          | .error e, _ => failures := failures.push (fail s!"as's bytes [{hex asBytes}] don't decode: {e}")
          | _, .error e => failures := failures.push (fail s!"normalise failed: {e}")
  IO.FS.writeFile (dir / "alts.txt") (String.join (alts.toList.map (· ++ "\n")))
  for f in failures.toList.take 50 do IO.eprintln s!"FAIL {f}"
  IO.println s!"encoding-oracle: {cases.size} instances: {exact} identical, {alts.size} alternative encodings, {failures.size} failures"
  return if failures.isEmpty then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["gen", m, seed, dir] =>
    match parseMode m, seed.toNat? with
    | some m, some seed => gen m seed dir; return 0
    | _, _ => IO.eprintln "bad mode or seed"; return 2
  | ["compare", m, seed, dir] =>
    match parseMode m, seed.toNat? with
    | some m, some seed => compare m seed dir
    | _, _ => IO.eprintln "bad mode or seed"; return 2
  | _ =>
    IO.eprintln "usage: encoding-oracle (gen|compare) (quick|large) SEED DIR"
    return 2
