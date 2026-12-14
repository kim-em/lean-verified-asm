/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Decode.Normalise

/-!
# Reading `objdump`'s AT&T text

The oracle's text path checks `objdump -d`'s disassembly of each instance against the original
instance: the mnemonic (modulo the size suffix `objdump` adds), the prefixes, and every operand
(register names and widths, immediates, memory operands with their segment, displacement,
base, index and scale, and branch targets). `objdump`'s output is parsed here for the forms the
generator produces; the expectation comes from the instance's normalised form. This is the
check that doesn't go through our decoder.
-/

namespace Encoding

open X86Asm.Encode

/-- An operand as `objdump` prints it. -/
inductive DOp where
  | reg (name : String)
  | imm (v : Int)
  | mem (seg : Option String) (disp : Int) (base index : Option String) (scale : Nat)
  | target (addr : Int)
  deriving Repr, BEq

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10) else none

/-- `0x1f`, `1f` or `-0x8`. -/
def parseNum (s : String) : Option Int :=
  let (neg, cs) := match s.toList with
    | '-' :: cs => (true, cs)
    | cs => (false, cs)
  let cs := match cs with
    | '0' :: 'x' :: cs => cs
    | cs => cs
  if cs.isEmpty then none else do
    let v ← cs.foldlM (fun a c => do return a * 16 + (← hexDigit? c)) 0
    return if neg then -(v : Int) else v

/-- Split an operand list at the commas outside parentheses. -/
def splitOperands (s : String) : List String :=
  let (cur, acc, _) := s.toList.foldl (fun (st : List Char × List String × Nat) c =>
    let (cur, acc, depth) := st
    if c = ',' ∧ depth = 0 then ([], acc ++ [String.ofList cur.reverse], depth)
    else (c :: cur, acc, if c = '(' then depth + 1 else if c = ')' then depth - 1 else depth))
    ([], [], 0)
  (acc ++ [String.ofList cur.reverse]).filter (· ≠ "")

def dropFirst (s : String) : String := String.ofList (s.toList.drop 1)
def dropLast (s : String) : String := String.ofList (s.toList.dropLast)

def parseOperand (s : String) : Option DOp :=
  let s := if s.startsWith "*" then dropFirst s else s
  if s.startsWith "$" then DOp.imm <$> parseNum (dropFirst s)
  else match s.splitOn " <" with
  | [a, _] => DOp.target <$> parseNum a
  | _ =>
    let (seg, rest) := match s.splitOn ":" with
      | [a, b] => (some (dropFirst a), b)
      | _ => (none, s)
    if seg.isNone ∧ rest.startsWith "%" ∧ (rest.splitOn "(").length = 1 then some (.reg (dropFirst rest))
    else
      -- `%eiz`/`%riz` (objdump's name for "no index" in a SIB byte) is kept: it shows the
      -- address size of an absolute address.
      let reg (x : String) : Option String := if x.isEmpty then none else some (dropFirst x)
      match rest.splitOn "(" with
      | [d] => do return .mem seg (← parseNum d) none none 1
      | [d, inner] => do
        let disp ← if d.isEmpty then some 0 else parseNum d
        match (dropLast inner).splitOn "," with
        | [b] => return .mem seg disp (reg b) none 1
        | [b, i, sc] => return .mem seg disp (reg b) (reg i) (← sc.toNat?)
        | _ => none
      | _ => none

/-- Prefix words `objdump` prints before a mnemonic. -/
def prefixWords : List String :=
  ["lock", "rep", "repz", "repnz", "addr32", "data16", "notrack", "bnd", "cs", "ds"]

/-- An instruction's text (comment removed): prefixes, mnemonic, operands. -/
def parseInsn (s : String) : Option (List String × String × List DOp) := do
  let s := (s.splitOn "#").headD ""
  let ws := (s.splitOn " ").filter (· ≠ "")
  let pfx := ws.takeWhile (· ∈ prefixWords)
  let mnem :: rest := ws.dropWhile (· ∈ prefixWords) | none
  let ops ← (splitOperands (" ".intercalate rest)).mapM parseOperand
  return (pfx, mnem, ops)

def reg64Names : Array String :=
  #["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi"]
def reg32Names : Array String := #["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi"]
def reg16Names : Array String := #["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"]
def reg8Names : Array String := #["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil"]

/-- The AT&T name of general-purpose register `n` at width `w`. -/
def gprName (w : Width) (n : Nat) : String :=
  if n < 8 then
    match w with
    | .W64 => reg64Names[n]! | .W32 => reg32Names[n]! | .W16 => reg16Names[n]! | .W8 => reg8Names[n]!
  else
    match w with
    | .W64 => s!"r{n}" | .W32 => s!"r{n}d" | .W16 => s!"r{n}w" | .W8 => s!"r{n}b"

def regName {w} : Reg w → String
  | .ah => "ah" | .bh => "bh" | .ch => "ch" | .dh => "dh"
  | .low g w => gprName w g.num

def regWName (r : RegW) : String := regName r.reg

def sfx : Width → String
  | .W8 => "b" | .W16 => "w" | .W32 => "l" | .W64 => "q"

def ccName : CondCode → String
  | .o => "o" | .no => "no" | .c => "b" | .nc => "ae" | .z => "e" | .nz => "ne" | .be => "be"
  | .a => "a" | .s => "s" | .ns => "ns" | .p => "p" | .np => "np" | .l => "l" | .ge => "ge"
  | .le => "le" | .g => "g"

/-- The mnemonics `objdump` may print for a normalised instruction (with or without a size
suffix). -/
def expectedMnems (n : NormInstr Int) : List String :=
  let w := n.size
  let sized (b : String) := [b, b ++ sfx w]
  match n.mnem with
  | .alu op => sized (match op with
    | .add => "add" | .or => "or" | .adc => "adc" | .sbb => "sbb" | .and => "and"
    | .sub => "sub" | .xor => "xor" | .cmp => "cmp")
  | .test => sized "test"
  | .mov => sized "mov" ++ sized "movabs"
  | .movsx sw => ["movs" ++ sfx sw ++ sfx w, "movsx", "movsxd"]
  | .movzx sw => ["movz" ++ sfx sw ++ sfx w, "movzx"]
  | .lea => sized "lea"
  | .xchg => sized "xchg"
  | .xadd => sized "xadd"
  | .cmpxchg => sized "cmpxchg"
  | .cmpxchg16b => ["cmpxchg16b"]
  | .unary op => sized (match op with
    | .not => "not" | .neg => "neg" | .mul => "mul" | .imul => "imul" | .div => "div"
    | .idiv => "idiv")
  | .inc => sized "inc"
  | .dec => sized "dec"
  | .imul2 | .imul3 => sized "imul"
  | .shift op => sized (match op with
    | .rol => "rol" | .ror => "ror" | .rcl => "rcl" | .rcr => "rcr" | .shl => "shl"
    | .shr => "shr" | .sar => "sar")
  | .shld => sized "shld"
  | .shrd => sized "shrd"
  | .bt op => sized (match op with | .bt => "bt" | .bts => "bts" | .btr => "btr" | .btc => "btc")
  | .scan op => sized (match op with
    | .bsf => "bsf" | .bsr => "bsr" | .popcnt => "popcnt" | .lzcnt => "lzcnt" | .tzcnt => "tzcnt")
  | .bswap => sized "bswap"
  | .cmov cc => sized ("cmov" ++ ccName cc)
  | .set cc => ["set" ++ ccName cc]
  | .jcc cc => ["j" ++ ccName cc]
  | .jmp => ["jmp", "jmpq"]
  | .call => ["call", "callq"]
  | .jrcxz => if n.addr = .W32 then ["jecxz"] else ["jrcxz"]
  | .ret => ["ret", "retq"]
  | .push => sized "push"
  | .pop => sized "pop"
  | .leave => sized "leave"
  | .cbw => [match w with | .W16 => "cbtw" | .W32 => "cwtl" | _ => "cltq"]
  | .cwd => [match w with | .W16 => "cwtd" | .W32 => "cltd" | _ => "cqto"]
  | .movs => ["movs", "movs" ++ sfx w]
  | .stos => ["stos", "stos" ++ sfx w]
  | .ud2 => ["ud2"]
  | .hlt => ["hlt"]
  | .endbr64 => ["endbr64"]
  | .mfence => ["mfence"]
  | .nop 2 => ["xchg"]
  | .nop _ => ["nop", "nopw", "nopl"]
  | .cld => ["cld"]
  | .std => ["std"]
  | .prefetch h => ["prefetch" ++ match h with | .nta => "nta" | .t0 => "t0" | .t1 => "t1" | .t2 => "t2"]
  | .sseMov op => [match op with
    | .movups => "movups" | .movaps => "movaps" | .movapd => "movapd" | .movdqa => "movdqa"
    | .movdqu => "movdqu" | .movss => "movss" | .movsd => "movsd"]
  | .sseOp op => [match op with
    | .addps => "addps" | .subps => "subps" | .paddd => "paddd" | .andps => "andps"
    | .andpd => "andpd" | .andnps => "andnps" | .andnpd => "andnpd" | .orps => "orps"
    | .orpd => "orpd" | .xorps => "xorps" | .xorpd => "xorpd" | .pand => "pand"
    | .pandn => "pandn" | .por => "por" | .pxor => "pxor" | .addss => "addss"
    | .addsd => "addsd" | .subss => "subss" | .subsd => "subsd" | .mulss => "mulss"
    | .mulsd => "mulsd" | .divss => "divss" | .divsd => "divsd" | .sqrtss => "sqrtss"
    | .sqrtsd => "sqrtsd" | .minss => "minss" | .minsd => "minsd" | .maxss => "maxss"
    | .maxsd => "maxsd" | .cvtss2sd => "cvtss2sd" | .cvtsd2ss => "cvtsd2ss"
    | .ucomiss => "ucomiss" | .ucomisd => "ucomisd" | .comiss => "comiss" | .comisd => "comisd"]
  -- `objdump` suffixes the integer width only for a memory source.
  | .cvtsi2ss => sized "cvtsi2ss"
  | .cvtsi2sd => sized "cvtsi2sd"
  | .cvttss2si => sized "cvttss2si"
  | .cvttsd2si => sized "cvttsd2si"
  | .pshufd => ["pshufd"]
  | .movdIn | .movdOut => [if w = .W64 then "movq" else "movd"]
  | .movqXX => ["movq"]
  | .adx op => sized (match op with | .adcx => "adcx" | .adox => "adox")
  | .mulx => sized "mulx"
  | .rorx => sized "rorx"
  | .shiftx op => sized (match op with | .shlx => "shlx" | .sarx => "sarx" | .shrx => "shrx")
  | .fma op ord sd =>
    let stem := match op with
      | .fmadd => "vfmadd" | .fmsub => "vfmsub" | .fnmadd => "vfnmadd" | .fnmsub => "vfnmsub"
    let order := match ord with | .o132 => "132" | .o213 => "213" | .o231 => "231"
    [stem ++ order ++ (if sd then "sd" else "ss")]

def scaleNum : Width → Nat
  | .W8 => 1 | .W16 => 2 | .W32 => 4 | .W64 => 8

def isBranchMnem : Mnem → Bool
  | .jcc _ | .jmp | .call | .jrcxz => true
  | _ => false

/-- The number of bits an immediate is compared modulo: the operand size (an immediate that the
processor sign-extends is printed at the full width), or 8 for counts and selectors. -/
def immBits (n : NormInstr Int) : Nat :=
  match immKind n.mnem n.size with
  | .u8 => 8
  | _ => match n.mnem with
    | .push => if n.size = .W16 then 16 else 64
    | _ => n.size.bits

/-- Check `objdump`'s text `txt` of an instance at `start`, `len` bytes long (in the object
`objdump` read), against the instance's normalised form `n`, resolved with its encoding of
`ourLen` bytes (`ripTarget`: a `%rip`-relative operand names a target, rather than giving a
constant displacement). `symbolic` marks the arguments whose value comes from an undefined symbol
(checked through the relocation instead); `relocSyms` are the symbols of `objdump`'s
relocations for the instance. Fails with a description of the first mismatch. -/
def checkText (txt : String) (n : NormInstr Int) (symbolic : List Bool) (relocSyms : List String)
    (symbols : List String) (start len ourLen : Int) (ripTarget : Bool) : Except String Unit := do
  let some (pfx, mnem, ops) := parseInsn txt | throw s!"can't parse '{txt}'"
  unless mnem ∈ expectedMnems n do throw s!"mnemonic {mnem}, want one of {expectedMnems n}"
  unless ("lock" ∈ pfx) = n.lock do throw s!"lock prefix {pfx}, want {n.lock}"
  unless ("notrack" ∈ pfx) = n.notrack do throw s!"notrack prefix {pfx}, want {n.notrack}"
  unless (("rep" ∈ pfx) || ("repz" ∈ pfx)) = n.rep do throw s!"rep prefix {pfx}, want {n.rep}"
  for s in symbols do
    unless relocSyms.any (·.startsWith s) do throw s!"no relocation against {s}: {relocSyms}"
  -- Forms whose operands are implicit, or that `objdump` shows differently.
  let si := gprName n.addr 6
  let di := gprName n.addr 7
  match n.mnem with
  | .nop _ => pure ()
  -- Newer `objdump` versions omit the implicit default segments `%ds:`/`%es:`; accept both.
  | .movs =>
    unless [some "ds", none].any (fun sd => [some "es", none].any fun se =>
        ops == [.mem sd 0 (some si) none 1, .mem se 0 (some di) none 1]) do
      throw s!"operands {repr ops}, want %ds:(%{si}),%es:(%{di})"
  | .stos =>
    unless [some "es", none].any fun se => ops == [.reg (gprName n.size 0), .mem se 0 (some di) none 1] do
      throw s!"operands {repr ops}, want %{gprName n.size 0},%es:(%{di})"
  | _ =>
  let args := n.args.zip (symbolic ++ List.replicate n.args.length false)
  -- `objdump` shows a shift by 1 (`D0`–`D3`) with or without the count.
  let args := match n.mnem, args with
    | .shift _, [d, (.imm 1, _)] => if ops.length = 1 then [d] else args
    | _, _ => args
  let want := args.reverse
  unless want.length = ops.length do throw s!"{ops.length} operands, want {want.length}: {repr ops}"
  for ((a, sym), d) in want.zip ops do
    let ok : Bool := match a, d with
      | .reg r, .reg s => regWName r = s
      | .xmm x, .reg s => s!"xmm{x}" = s
      | .imm v, .target t => sym || (isBranchMnem n.mnem && (t - (start + ourLen + v)) % 2 ^ 64 = 0)
      | .imm v, .imm p => sym || (!isBranchMnem n.mnem && (p - v) % 2 ^ immBits n = 0)
      | .mem m, .mem seg disp b i sc =>
        let regName (r : Reg64) : String := gprName n.addr r.num
        let segOk := seg = m.seg.map fun | .fs => "fs" | .gs => "gs"
        let baseOk := b = m.base.map fun
          | .rip => if n.addr = .W32 then "eip" else "rip"
          | .reg r => regName r
        -- An absolute address (no base, no index) at a 32-bit address size is SIB with no
        -- base and no index, which objdump shows as `disp(,%eiz,1)`, or a `moffs32` (GNU
        -- `as`'s choice for the accumulator), which it shows with `addr32`; at a 64-bit size
        -- it shows the 64-bit address and neither.
        let absolute := m.base.isNone && m.index.isNone
        let aw32 := n.addr = .W32
        let idxOk := match m.index with
          | none =>
            if absolute then
              if aw32 then (i = some "eiz" && sc = 1) || (i.isNone && "addr32" ∈ pfx)
              else i.isNone && "addr32" ∉ pfx
            else i.isNone
          | some ix => i = some (regName ix.reg) && sc = scaleNum ix.scale
        let dispOk := sym || match m.base with
          -- A `%rip` operand naming a target keeps it whatever the encoding's length; a
          -- constant displacement is the displacement.
          | some .rip => (disp - (if ripTarget then m.disp + ourLen - len else m.disp)) % 2 ^ 32 = 0
          | _ =>
            if absolute then
              let bits := if aw32 then 32 else 64
              0 ≤ disp && disp < 2 ^ bits && (disp - m.disp) % 2 ^ bits = 0
            else (disp - m.disp) % 2 ^ 32 = 0
        segOk && baseOk && idxOk && dispOk
      | _, _ => false
    unless ok do throw s!"operand {repr d}, want {repr a}"
  pure ()

end Encoding
