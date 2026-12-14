/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Asm.Encode.Encode

/-!
# From Kraken instructions to normalised instructions, and `encode`

`lower : Instr → Except EncodeError (NormInstr Value)` maps a Kraken instruction to its
canonical normalised form:

* constant expressions become `Value`s (`Value.ofConstExpr`); constant immediates are checked
  against the range GNU `as` accepts for their field and reduced to the canonical
  representation (`ImmKind.canon`); constant displacements at a 32-bit address size, and of a
  `lea` into a 16- or 32-bit register, may be given unsigned and are reduced to signed 32 bits;
* aliases merge: `imul $i, r` is `imul $i, r, r`; `test r, m` is `test m, r`; `xchg acc, r` is
  `xchg r, acc` (the operands of `xchg` are symmetric, and `90+r` encodes both);
* sizeless instructions get size `W64`, and the address size is `W64` unless it matters (a
  memory operand, a string instruction, `jrcxz`);
* the `rorx` count is an 8-bit selector, `[-128, 255]` as for `pshufd` (GNU `as`'s range,
  observed as a black box), kept unsigned;
* the PC-relative TLS modifiers are allowed only in their psABI forms, `movq`/`addq
  sym@gottpoff(%rip), %r64` and `leaq sym@tlsgd(%rip), %rdi` (or `@tlsld`), and a 64-bit `push`
  of a GOT slot is refused (`modifierCheck`, which `encodeNorm` makes too);
* instructions outside the supported set (AVX, AVX-512, SHA, SSSE3, SSE4.1, and `.align`
  padding) are rejected with `EncodeError.unsupported`.

`encode bs i` is `lower` followed by `encodeNorm bs` and `Encoding.serialize`.
-/

@[expose] public section

namespace X86Asm.Encode

/-- The PC-relative TLS modifier (`@gottpoff`, `@tlsgd`, `@tlsld`) of `sym@m`, `sym@m + k` or
`sym@m - k` (unanchored), if any. -/
def unanchoredPcTls : ConstExpr → Option SymModifier
  | .sym m _ | .add (.sym m _) (.int64 _) | .sub (.sym m _) (.int64 _) =>
    if m = .gottpoff ∨ m = .tlsgd ∨ m = .tlsld then some m else none
  | _ => none

/-- A field value, from a constant expression. Outside a `%rip`-relative displacement (`rip`
false: an immediate, another displacement, a branch target), an unanchored PC-relative TLS
reference is unencodable (`tlsFormError`, as for the anchored ones in `noPcModifier` and
`modifierCheck`): GNU `as` 2.46 rejects `$t@gottpoff`, `t@gottpoff(%rax)`, `jmp t@tlsgd`, ...
rather than the expression. -/
def cexpr (e : ConstExpr) (rip : Bool := false) : Except EncodeError Value :=
  match rip, unanchoredPcTls e with
  | false, some m => .error (tlsFormError m)
  | _, _ => Value.ofConstExpr e

/-- A PC-relative modifier (`@GOTPCREL`, `@PLT`, `@gottpoff`, `@tlsgd`, `@tlsld`) is supported
only where Kraken's parser admits one, in a `%rip`-relative displacement or a branch target:
elsewhere the field would not be measured from the end of the instruction the way the
relocation is. -/
def noPcModifier (v : Value) : Except EncodeError Value :=
  match v with
  | .sym _ _ _ (some m) =>
    -- The TLS ones are unencodable there: `as` 2.46 accepts them only in their psABI forms.
    if m = .gottpoff ∨ m = .tlsgd ∨ m = .tlsld then .error (tlsFormError m)
    else if m.pcRelative then .error (.unsupported s!"@{m} outside a %rip-relative displacement or a branch target")
    else .ok v
  | v => .ok v

/-- Whether a constant fits an `n`-bit field that the processor doesn't extend: its magnitude is
below `2^n`, so it is either an unsigned or a negated `n`-bit value and its low `n` bits are
meant (the range GNU `as` accepts; it warns that it shortens anything wider). -/
def fitsNarrow (n : Nat) (v : Int) : Bool := -2 ^ n < v ∧ v < 2 ^ n

/-- Whether a constant is a `w`-bit operand-size immediate: a signed or an unsigned `w`-bit
value, `[-2^(w-1), 2^w)`. GNU `as` also accepts the negated values `(-2^w, -2^(w-1))` (keeping
the low `w` bits), but picks the field width from the value as written, so it encodes
`addl $-4294967295, %r15d` (which is `$1`) with an `imm32` where the canonical value takes an
`imm8`: a different length. They are refused, so our length is `as`'s. -/
def fitsImm (w : Nat) (v : Int) : Bool := -2 ^ (w - 1) ≤ v ∧ v < 2 ^ w

/-- A constant immediate of kind `k`, checked against its field's range and made canonical:
`[-2^(w-1), 2^w)` for a `w`-bit operand-size immediate (`fitsImm`; `w < 64`, the 64-bit
ranges depend on the encoding, so `encodeNorm` checks them), `[0, 255]` for a count, and
`[-128, 255]` for a selector (`sel`, the `pshufd` order). Symbolic immediates are left to their
relocation. -/
def lowerImm (k : ImmKind) (e : ConstExpr) (sel := false) : Except EncodeError Value := do
  match ← cexpr e with
  | .const v =>
    match k with
    | .opsize .W64 | .rel => return .const v
    | .opsize w =>
      if fitsImm w.bits v then return .const (k.canon v)
      else throw (.immOutOfRange v (-2 ^ (w.bits - 1)) (2 ^ w.bits - 1))
    | .u8 =>
      let lo : Int := if sel then -128 else 0
      if lo ≤ v ∧ v ≤ 255 then return .const (k.canon v) else throw (.immOutOfRange v lo 255)
  | v => noPcModifier v

/-- A memory operand. When only the low 32 bits of the address count (`narrow`: a 32-bit
address size, or a `lea` into a 16- or 32-bit register), a constant displacement of magnitude
below `2^32` is the same as its signed 32-bit counterpart; otherwise it must be signed 32-bit
(checked by `encodeNorm`, which also allows the 64-bit `moffs` forms). -/
def lowerMem (aw : Width) (a : AddrExpr) (narrow : Bool := aw == .W32) :
    Except EncodeError (Mem Value) := do
  let disp ← match narrow, ← cexpr a.disp (rip := a.base = some .rip) with
    | true, .const v =>
      if fitsNarrow 32 v then pure (.const (signed 32 v)) else throw (.dispOutOfRange v)
    | _, v => if a.base = some .rip then pure v else noPcModifier v
  -- GNU `as` has no relocation for `@tpoff`/`@dtpoff` in a `%rip`-relative field.
  if let (some .rip, .sym _ _ none (some m)) := (a.base, disp) then
    throw (.modifierField m "a %rip-relative displacement")
  return { base := a.base, index := a.idx, disp, seg := a.seg }

def lowerRm {w} (aw : Width) : RegOrMem w → Except EncodeError (Arg Value)
  | .reg r => .ok (.reg ⟨w, r⟩)
  | .mem a => .mem <$> lowerMem aw a

def lowerOperand {w} (aw : Width) (k : ImmKind) : Operand w → Except EncodeError (Arg Value)
  | .regOrMem x => lowerRm aw x
  | .imm e => .imm <$> lowerImm k e

def lowerCount : ShiftCountExpr → Except EncodeError (Arg Value)
  | .cl => .ok (.reg ⟨.W8, .low .rcx .W8⟩)
  | .imm8 e => .imm <$> lowerImm .u8 e

def lowerTarget (aw : Width) : RelRegOrMem → Except EncodeError (Arg Value)
  | .rel e => .imm <$> cexpr e
  | .reg r => .ok (.reg ⟨.W64, r⟩)
  | .mem a => .mem <$> lowerMem aw a

/-- An xmm register operand; `ymm`/`zmm` registers have no legacy SSE encoding, and
`xmm16`–`xmm31` need EVEX. -/
def lowerXmm {w} : AvxReg w → Except EncodeError (Arg Value)
  | .xmm r => if r.num < 16 then .ok (.xmm r.num) else .error (.invalidRegister s!"%x{r}")
  | .ymm r => .error (.invalidRegister s!"%y{r}")
  | .zmm r => .error (.invalidRegister s!"%z{r}")

def lowerAvxRm {w} (aw : Width) : AvxRegOrMem w → Except EncodeError (Arg Value)
  | .avx r => lowerXmm r
  | .mem a => .mem <$> lowerMem aw a

/-- The branch displacement to a label, measured from the end of the instruction. -/
def labelRel (l : Kraken.Label) : Value := .sym l 0 (some .finish) none

/-- Lower an operation of size `w` at address size `aw`. -/
def lowerOp (aw : Width) (w : Width) (op : Operation w) :
    Except EncodeError (NormInstr Value) := do
  let mk (m : Mnem) (args : List (Arg Value)) (size := w) : NormInstr Value :=
    { mnem := m, size, addr := aw, args }
  let imm := immKind
  let unsup (what : String) : Except EncodeError (NormInstr Value) := throw (.unsupported what)
  match op with
  | .mov d x => return mk .mov [← lowerRm aw d, ← lowerOperand aw (imm .mov w) x]
  | .movsx (w' := w') d x =>
    if w' = w then unsup "movsx between operands of the same width (a discouraged alias of mov)"
    else return mk (.movsx w') [← lowerRm aw d, ← lowerRm aw x]
  | .movzx (w' := w') d x =>
    if w' = w then unsup "movzx between operands of the same width (a discouraged alias of mov)"
    else return mk (.movzx w') [← lowerRm aw d, ← lowerRm aw x]
  | .push x => return mk .push [← lowerOperand aw (imm .push w) x]
  | .pop d => return mk .pop [← lowerRm aw d]
  | .leave => return mk .leave []
  | .setcc cc d => return mk (.set cc) [← lowerRm aw d]
  | .cmovcc cc d x => return mk (.cmov cc) [.reg ⟨w, d⟩, ← lowerRm aw x]
  | .cbw => return mk .cbw []
  | .cwd => return mk .cwd []
  | .movs rep => return { mk .movs [] with rep }
  | .stos rep => return { mk .stos [] with rep }
  | .lea d a =>
    -- A 16- or 32-bit destination keeps only the low bits of the address.
    return mk .lea [.reg ⟨w, d⟩, .mem (← lowerMem aw a (narrow := aw == .W32 || w == .W16 || w == .W32))]
  | .add d x => return mk (.alu .add) [← lowerRm aw d, ← lowerOperand aw (imm (.alu .add) w) x]
  | .adc d x => return mk (.alu .adc) [← lowerRm aw d, ← lowerOperand aw (imm (.alu .adc) w) x]
  | .sub d x => return mk (.alu .sub) [← lowerRm aw d, ← lowerOperand aw (imm (.alu .sub) w) x]
  | .sbb d x => return mk (.alu .sbb) [← lowerRm aw d, ← lowerOperand aw (imm (.alu .sbb) w) x]
  | .and d x => return mk (.alu .and) [← lowerRm aw d, ← lowerOperand aw (imm (.alu .and) w) x]
  | .or d x => return mk (.alu .or) [← lowerRm aw d, ← lowerOperand aw (imm (.alu .or) w) x]
  | .xor d x => return mk (.alu .xor) [← lowerRm aw d, ← lowerOperand aw (imm (.alu .xor) w) x]
  | .cmp a b => return mk (.alu .cmp) [← lowerRm aw a, ← lowerOperand aw (imm (.alu .cmp) w) b]
  | .adcx d x => return mk (.adx .adcx) [.reg ⟨w, d⟩, ← lowerRm aw x]
  | .adox d x => return mk (.adx .adox) [.reg ⟨w, d⟩, ← lowerRm aw x]
  | .inc d => return mk .inc [← lowerRm aw d]
  | .dec d => return mk .dec [← lowerRm aw d]
  | .neg d => return mk (.unary .neg) [← lowerRm aw d]
  | .not d => return mk (.unary .not) [← lowerRm aw d]
  | .mul x => return mk (.unary .mul) [← lowerRm aw x]
  | .imul1 x => return mk (.unary .imul) [← lowerRm aw x]
  | .div x => return mk (.unary .div) [← lowerRm aw x]
  | .idiv x => return mk (.unary .idiv) [← lowerRm aw x]
  | .mulx hi lo x => return mk .mulx [.reg ⟨w, hi⟩, .reg ⟨w, lo⟩, ← lowerRm aw x]
  | .imul none a (.imm e) =>
    let a ← lowerRm aw a
    return mk .imul3 [a, a, .imm (← lowerImm (imm .imul3 w) e)]
  | .imul none a (.regOrMem b) => return mk .imul2 [← lowerRm aw a, ← lowerRm aw b]
  | .imul (some d) a (.imm e) =>
    return mk .imul3 [← lowerRm aw d, ← lowerRm aw a, .imm (← lowerImm (imm .imul3 w) e)]
  | .imul (some _) _ (.regOrMem _) =>
    throw (.invalidOperands "three-operand imul without an immediate")
  | .test a b =>
    match a, b with
    | .reg r, .regOrMem (.mem m) => return mk .test [.mem (← lowerMem aw m), .reg ⟨w, r⟩]
    | a, b => return mk .test [← lowerRm aw a, ← lowerOperand aw (imm .test w) b]
  | .shl d c => return mk (.shift .shl) [← lowerRm aw d, ← lowerCount c]
  | .shr d c => return mk (.shift .shr) [← lowerRm aw d, ← lowerCount c]
  | .sar d c => return mk (.shift .sar) [← lowerRm aw d, ← lowerCount c]
  | .rol d c => return mk (.shift .rol) [← lowerRm aw d, ← lowerCount c]
  | .ror d c => return mk (.shift .ror) [← lowerRm aw d, ← lowerCount c]
  | .rcl d c => return mk (.shift .rcl) [← lowerRm aw d, ← lowerCount c]
  | .rcr d c => return mk (.shift .rcr) [← lowerRm aw d, ← lowerCount c]
  | .shld d x c => return mk .shld [← lowerRm aw d, .reg ⟨w, x⟩, ← lowerCount c]
  | .shrd d x c => return mk .shrd [← lowerRm aw d, .reg ⟨w, x⟩, ← lowerCount c]
  | .bswap d => return mk .bswap [.reg ⟨w, d⟩]
  | .tzcnt d x => return mk (.scan .tzcnt) [.reg ⟨w, d⟩, ← lowerRm aw x]
  | .lzcnt d x => return mk (.scan .lzcnt) [.reg ⟨w, d⟩, ← lowerRm aw x]
  | .bsf d x => return mk (.scan .bsf) [.reg ⟨w, d⟩, ← lowerRm aw x]
  | .bsr d x => return mk (.scan .bsr) [.reg ⟨w, d⟩, ← lowerRm aw x]
  | .popcnt d x => return mk (.scan .popcnt) [.reg ⟨w, d⟩, ← lowerRm aw x]
  | .bt d x => return mk (.bt .bt) [← lowerRm aw d, ← lowerOperand aw (imm (.bt .bt) w) x]
  | .bts d x => return mk (.bt .bts) [← lowerRm aw d, ← lowerOperand aw (imm (.bt .bts) w) x]
  | .btr d x => return mk (.bt .btr) [← lowerRm aw d, ← lowerOperand aw (imm (.bt .btr) w) x]
  | .btc d x => return mk (.bt .btc) [← lowerRm aw d, ← lowerOperand aw (imm (.bt .btc) w) x]
  | .xchg d x =>
    let x : RegW := ⟨w, x⟩
    match d with
    | .reg d =>
      let d : RegW := ⟨w, d⟩
      if w ≠ .W8 ∧ isAcc d ∧ !isAcc x then return mk .xchg [.reg x, .reg d]
      else return mk .xchg [.reg d, .reg x]
    | d => return mk .xchg [← lowerRm aw d, .reg x]
  | .xadd d x => return mk .xadd [← lowerRm aw d, .reg ⟨w, x⟩]
  | .cmpxchg d x => return mk .cmpxchg [← lowerRm aw d, .reg ⟨w, x⟩]
  | .cmpxchg16b a => return mk .cmpxchg16b [.mem (← lowerMem aw a)] (size := .W64)
  | .rorx d x i =>
    return mk .rorx [.reg ⟨w, d⟩, ← lowerRm aw x, .imm (← lowerImm .u8 i (sel := true))]
  | .shlx d x c => return mk (.shiftx .shlx) [.reg ⟨w, d⟩, ← lowerRm aw x, .reg ⟨w, c⟩]
  | .shrx d x c => return mk (.shiftx .shrx) [.reg ⟨w, d⟩, ← lowerRm aw x, .reg ⟨w, c⟩]
  | .sarx d x c => return mk (.shiftx .sarx) [.reg ⟨w, d⟩, ← lowerRm aw x, .reg ⟨w, c⟩]
  | .cld => return mk .cld [] (size := .W64)
  | .std => return mk .std [] (size := .W64)
  | .jcc cc l => return mk (.jcc cc) [.imm (labelRel l)] (size := .W64)
  | .jrcxz l => return mk .jrcxz [.imm (labelRel l)] (size := .W64)
  | .jmp t nt => return { mk .jmp [← lowerTarget aw t] (size := .W64) with notrack := nt }
  | .call t nt => return { mk .call [← lowerTarget aw t] (size := .W64) with notrack := nt }
  | .ret => return mk .ret [] (size := .W64)
  | .ud2 => return mk .ud2 [] (size := .W64)
  | .hlt => return mk .hlt [] (size := .W64)
  | .endbr64 => return mk .endbr64 [] (size := .W64)
  | .nop n => return mk (.nop n) [] (size := .W64)
  | .nopalign .. => unsup ".align padding (a layout directive)"
  | .prefetch h a => return mk (.prefetch h) [.mem (← lowerMem aw a)] (size := .W64)
  | .mfence => return mk .mfence [] (size := .W64)

/-- Lower a legacy SSE operation or an FMA3 scalar one (the other AVX ones, AVX-512, SHA, SSSE3
and SSE4.1 are unsupported). -/
def lowerAvxOp (aw : Width) (w : AvxWidth) (op : AvxOperation w) :
    Except EncodeError (NormInstr Value) := do
  let mk (m : Mnem) (args : List (Arg Value)) (size := Width.W64) : NormInstr Value :=
    { mnem := m, size, addr := aw, args }
  let unsup (what : String) : Except EncodeError (NormInstr Value) := throw (.unsupported what)
  let rm {w} (x : AvxRegOrMem w) := lowerAvxRm aw x
  -- `%xmm16`–`%xmm31` take the EVEX (AVX-512) encoding, which GNU `as` writes and the encoder
  -- does not have.
  let fx (r : AvxReg .W128) : Except EncodeError (Arg Value) :=
    match r with
    | .xmm x => if x.num < 16 then .ok (.xmm x.num)
      else .error (.unsupported s!"%x{x} in an FMA instruction (EVEX, AVX-512)")
  let fma (o : FmaOp) (ord : FmaOrder) (sd : Bool) (d s2 : AvxReg .W128) (s3 : AvxRegOrMem .W128) :
      Except EncodeError (NormInstr Value) := do
    let s3 ← match s3 with
      | .avx r => fx r
      | .mem a => .mem <$> lowerMem aw a
    return mk (.fma o ord sd) [← fx d, ← fx s2, s3]
  match op with
  | .movups d x => return mk (.sseMov .movups) [← rm d, ← rm x]
  | .movaps d x => return mk (.sseMov .movaps) [← rm d, ← rm x]
  | .movapd d x => return mk (.sseMov .movapd) [← rm d, ← rm x]
  | .movdqa d x => return mk (.sseMov .movdqa) [← rm d, ← rm x]
  | .movdqu d x => return mk (.sseMov .movdqu) [← rm d, ← rm x]
  | .movss d x => return mk (.sseMov .movss) [← rm d, ← rm x]
  | .movsd d x => return mk (.sseMov .movsd) [← rm d, ← rm x]
  | .addps d x => return mk (.sseOp .addps) [← rm d, ← rm x]
  | .subps d x => return mk (.sseOp .subps) [← rm d, ← rm x]
  | .paddd d x => return mk (.sseOp .paddd) [← rm d, ← rm x]
  | .andps d x => return mk (.sseOp .andps) [← rm d, ← rm x]
  | .andpd d x => return mk (.sseOp .andpd) [← rm d, ← rm x]
  | .andnps d x => return mk (.sseOp .andnps) [← rm d, ← rm x]
  | .andnpd d x => return mk (.sseOp .andnpd) [← rm d, ← rm x]
  | .orps d x => return mk (.sseOp .orps) [← rm d, ← rm x]
  | .orpd d x => return mk (.sseOp .orpd) [← rm d, ← rm x]
  | .xorps d x => return mk (.sseOp .xorps) [← rm d, ← rm x]
  | .xorpd d x => return mk (.sseOp .xorpd) [← rm d, ← rm x]
  | .pand d x => return mk (.sseOp .pand) [← rm d, ← rm x]
  | .pandn d x => return mk (.sseOp .pandn) [← rm d, ← rm x]
  | .por d x => return mk (.sseOp .por) [← rm d, ← rm x]
  | .pxor d x => return mk (.sseOp .pxor) [← rm d, ← rm x]
  | .pshufd d x i => return mk .pshufd [← rm d, ← rm x, .imm (← lowerImm .u8 i (sel := true))]
  | .addss d x => return mk (.sseOp .addss) [← lowerXmm d, ← rm x]
  | .addsd d x => return mk (.sseOp .addsd) [← lowerXmm d, ← rm x]
  | .subss d x => return mk (.sseOp .subss) [← lowerXmm d, ← rm x]
  | .subsd d x => return mk (.sseOp .subsd) [← lowerXmm d, ← rm x]
  | .mulss d x => return mk (.sseOp .mulss) [← lowerXmm d, ← rm x]
  | .mulsd d x => return mk (.sseOp .mulsd) [← lowerXmm d, ← rm x]
  | .divss d x => return mk (.sseOp .divss) [← lowerXmm d, ← rm x]
  | .divsd d x => return mk (.sseOp .divsd) [← lowerXmm d, ← rm x]
  | .sqrtss d x => return mk (.sseOp .sqrtss) [← lowerXmm d, ← rm x]
  | .sqrtsd d x => return mk (.sseOp .sqrtsd) [← lowerXmm d, ← rm x]
  | .minss d x => return mk (.sseOp .minss) [← lowerXmm d, ← rm x]
  | .minsd d x => return mk (.sseOp .minsd) [← lowerXmm d, ← rm x]
  | .maxss d x => return mk (.sseOp .maxss) [← lowerXmm d, ← rm x]
  | .maxsd d x => return mk (.sseOp .maxsd) [← lowerXmm d, ← rm x]
  | .cvtss2sd d x => return mk (.sseOp .cvtss2sd) [← lowerXmm d, ← rm x]
  | .cvtsd2ss d x => return mk (.sseOp .cvtsd2ss) [← lowerXmm d, ← rm x]
  | .ucomiss d x => return mk (.sseOp .ucomiss) [← lowerXmm d, ← rm x]
  | .ucomisd d x => return mk (.sseOp .ucomisd) [← lowerXmm d, ← rm x]
  | .comiss d x => return mk (.sseOp .comiss) [← lowerXmm d, ← rm x]
  | .comisd d x => return mk (.sseOp .comisd) [← lowerXmm d, ← rm x]
  | .cvtsi2ss n d x => return mk .cvtsi2ss [← lowerXmm d, ← lowerRm aw x] (size := n)
  | .cvtsi2sd n d x => return mk .cvtsi2sd [← lowerXmm d, ← lowerRm aw x] (size := n)
  | .cvttss2si n d x => return mk .cvttss2si [.reg ⟨n, d⟩, ← rm x] (size := n)
  | .cvttsd2si n d x => return mk .cvttsd2si [.reg ⟨n, d⟩, ← rm x] (size := n)
  | .movIn n d x => return mk .movdIn [← lowerXmm d, ← lowerRm aw x] (size := n)
  | .movOut n d x => return mk .movdOut [← lowerRm aw d, ← lowerXmm x] (size := n)
  | .movq d x => return mk .movqXX [← lowerXmm d, ← lowerXmm x]
  | .vfmadd132ss d s2 s3 => fma .fmadd .o132 false d s2 s3
  | .vfmadd132sd d s2 s3 => fma .fmadd .o132 true d s2 s3
  | .vfmadd213ss d s2 s3 => fma .fmadd .o213 false d s2 s3
  | .vfmadd213sd d s2 s3 => fma .fmadd .o213 true d s2 s3
  | .vfmadd231ss d s2 s3 => fma .fmadd .o231 false d s2 s3
  | .vfmadd231sd d s2 s3 => fma .fmadd .o231 true d s2 s3
  | .vfmsub132ss d s2 s3 => fma .fmsub .o132 false d s2 s3
  | .vfmsub132sd d s2 s3 => fma .fmsub .o132 true d s2 s3
  | .vfmsub213ss d s2 s3 => fma .fmsub .o213 false d s2 s3
  | .vfmsub213sd d s2 s3 => fma .fmsub .o213 true d s2 s3
  | .vfmsub231ss d s2 s3 => fma .fmsub .o231 false d s2 s3
  | .vfmsub231sd d s2 s3 => fma .fmsub .o231 true d s2 s3
  | .vfnmadd132ss d s2 s3 => fma .fnmadd .o132 false d s2 s3
  | .vfnmadd132sd d s2 s3 => fma .fnmadd .o132 true d s2 s3
  | .vfnmadd213ss d s2 s3 => fma .fnmadd .o213 false d s2 s3
  | .vfnmadd213sd d s2 s3 => fma .fnmadd .o213 true d s2 s3
  | .vfnmadd231ss d s2 s3 => fma .fnmadd .o231 false d s2 s3
  | .vfnmadd231sd d s2 s3 => fma .fnmadd .o231 true d s2 s3
  | .vfnmsub132ss d s2 s3 => fma .fnmsub .o132 false d s2 s3
  | .vfnmsub132sd d s2 s3 => fma .fnmsub .o132 true d s2 s3
  | .vfnmsub213ss d s2 s3 => fma .fnmsub .o213 false d s2 s3
  | .vfnmsub213sd d s2 s3 => fma .fnmsub .o213 true d s2 s3
  | .vfnmsub231ss d s2 s3 => fma .fnmsub .o231 false d s2 s3
  | .vfnmsub231sd d s2 s3 => fma .fnmsub .o231 true d s2 s3
  | .pshufb .. => unsup "pshufb (SSSE3)"
  | .palignr .. => unsup "palignr (SSSE3)"
  | .pblendw .. => unsup "pblendw (SSE4.1)"
  | .sha256rnds2 .. | .sha256msg1 .. | .sha256msg2 .. => unsup "SHA extensions"
  | .vmovups .. | .vmovaps .. | .vmovdqa .. | .vmovdqu .. | .vmovIn .. | .vmovOut ..
  | .vmovq .. | .vzeroupper => unsup "AVX"
  | .vmovdqu32 .. | .vmovdqa32 .. | .vpaddd .. | .vprord .. | .vpsrld .. | .vpternlogd ..
  | .vpshufb .. | .vshufps .. | .vpermi2q .. | .vpermi2d .. | .vinserti64x4 .. =>
    unsup "AVX/AVX-512"

/-- The address size is kept only where it changes the encoding. -/
def normAddr (n : NormInstr Value) : NormInstr Value :=
  if n.hasMem || n.mnem.usesAddrSize then n else { n with addr := .W64 }

/-- The canonical normalised form of a Kraken instruction. -/
def lower : Instr → Except EncodeError (NormInstr Value)
  | .regular aw w op lock => do
    let n := normAddr { (← lowerOp aw w op) with lock }
    modifierCheck n
    return n
  | .avx aw w op => do
    -- Legacy SSE and FMA3 scalar instructions take only 128-bit registers.
    let n ← lowerAvxOp aw w op
    if w ≠ .W128 then throw (.invalidRegister s!"{w} operands in a legacy SSE or FMA instruction")
    let n := normAddr n
    modifierCheck n
    return n

/-- Encode a Kraken instruction, with branches to labels in the given form. -/
def encode (i : Instr) (bs : BranchSize := .near) (movabs : Bool := false) :
    Except EncodeError Fragment := do
  let n ← lower i
  let e ← encodeNorm bs n movabs
  return e.serialize

end X86Asm.Encode
