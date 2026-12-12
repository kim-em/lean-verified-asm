/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Program.LandingPads
public import LeanX86Asm.Program.CodeModel

/-!
# Hardening checks: shadow-stack compatibility and the stack-protector shape

**Shadow stacks** (CET SHSTK). With a shadow stack, every `call` also pushes its return address
on a second stack the program cannot write, and every `ret` faults unless the return address it
pops from `%rsp` equals the shadow stack's. The `.note.gnu.property` note declares SHSTK only
when every function in the object is *shadow-stack compatible*: it returns only to the address
its caller pushed. `shstkIssues` decides whether the bit may be set, so it is sound and
conservative: whenever it cannot establish compatibility it reports an issue. It is an abstract
interpretation of `%rsp` (`St`: the depth `d = CFA - %rsp` or a lower bound `lo`, the frame
pointer, the intact stack marks, the canary slot, a bounded register) over each code section
entry, in program order, from every function entry at `d = 8`, with a fixed point at labels.
The rules, all of them refusals when they do not hold, are listed in `docs/ASM.md`
("Hardening"): only the frame's own moves of `%rsp` (`stackEffect`); `ret` and tail calls at
`d = 8`; no store that may overlap the return-address slot (`memWrites`, `mayHit`; at an
unknown depth only below the slot for every depth the bound allows); no taking of the slot's
address; no calls to local code labels that are not function entries; indirect jumps only as
tail calls at `d = 8` or as recognised jump-table dispatches whose cases get the dispatch's
state (`jumpTables`); no indirect calls or indirect tail calls when a code address other than a
plain function entry is taken (`strayCodeAddresses`); fall-through into an entry marker only at
`d = 8`; and no executed bytes, words or zeros other than the TLS general-dynamic padding.

A store through a pointer register other than `%rsp` and the frame pointer is not followed:
one that hits the return address is a memory-safety bug (an overflow), which the shadow stack
catches at run time by faulting at the `ret`.

**The stack protector** (`protectorIssues`, for `--stack-protector`). The prologue must save
the guard in a frame slot (`movq %fs:0x28, %r; movq %r, m`, tracked like the depth: forgotten
when a store may hit it), and every `ret` in a code section must be preceded, after the last
label before it, by the check against that slot: `movq m, %r; xorq %fs:0x28, %r; jne L` (or
`cmpq %fs:0x28, %r`) followed only by the epilogue (`pop`, `addq $imm, %rsp`,
`leaq k(%rbp), %rsp`, `movq %rbp, %rsp`, `leave`), where `L` is a label of the same section
entry whose next instruction is `call __stack_chk_fail` (direct or through the PLT).
`Frame.functionWith` emits exactly this for a protected frame. Jumps out of a function (tail
calls) are not checked; the frame layer emits none.
-/

@[expose] public section

namespace LeanX86Asm.Hardening

open Kraken.X64

/-! ## Registers and memory an instruction writes -/

/-- The 64-bit register a register operand belongs to (`none` for `%ah`–`%dh`, which belong to
`%rax`–`%rdx`, never `%rsp`/`%rbp`). -/
def reg64 {w : Width} : Reg w → Option Reg64
  | .low r _ => some r
  | _ => none

/-- The explicit destination of an operation, if any (register or memory). -/
def dst {w : Width} : Operation w → Option (RegOrMem w)
  | .mov d _ | .movsx d _ | .movzx d _ | .pop d | .setcc _ d | .add d _ | .adc d _
  | .sub d _ | .sbb d _ | .and d _ | .not d | .or d _ | .xor d _ | .shl d _ | .shr d _
  | .sar d _ | .shld d _ _ | .shrd d _ _ | .rol d _ | .ror d _ | .rcl d _ | .rcr d _
  | .bts d _ | .btr d _ | .btc d _ | .xchg d _ | .xadd d _ | .cmpxchg d _ => some d
  | .inc d | .dec d | .neg d => some d
  | .cmovcc _ r _ | .lea r _ | .adcx r _ | .adox r _ | .bswap r | .tzcnt r _ | .lzcnt r _
  | .bsf r _ | .bsr r _ | .popcnt r _ | .rorx r _ _ | .shlx r _ _ | .shrx r _ _
  | .sarx r _ _ => some (.reg r)
  | .imul (some d) _ _ => some d
  | .imul none s _ => some s
  | _ => none

/-- The registers an operation writes besides its explicit destination. -/
def otherWrites {w : Width} : Operation w → List Reg64
  | .xchg _ s | .xadd _ s => (reg64 s).toList
  | .mulx hi lo _ => (reg64 hi).toList ++ (reg64 lo).toList
  | .cmpxchg _ _ | .cmpxchg16b _ => [.rax, .rdx]
  | .mul _ | .imul1 _ | .div _ | .idiv _ | .cwd => [.rax, .rdx]
  | .cbw => [.rax]
  | .movs _ => [.rsi, .rdi, .rcx]
  | .stos _ => [.rdi, .rcx]
  | .push _ | .pop _ | .call .. | .ret => [.rsp]
  | .leave => [.rsp, .rbp]
  | _ => []

/-- Every general-purpose register the instruction may write. -/
def writes : Instr → List Reg64
  | .regular _ _ op _ =>
    (match dst op with | some (.reg r) => (reg64 r).toList | _ => []) ++ otherwise op
  | .avx _ _ op => match op with
    | .movOut _ (.reg r) _ | .vmovOut _ (.reg r) _ => (reg64 r).toList
    | _ => []
where otherwise {w : Width} (op : Operation w) : List Reg64 := otherWrites op

/-- The first operand of a vector operation when it is a destination. -/
def avxDst {w : AvxWidth} : AvxOperation w → Option (AvxRegOrMem w)
  | .movups d _ | .vmovups d _ | .movaps d _ | .vmovaps d _ | .movapd d _ | .vmovdqa d _
  | .subps d _ | .addps d _ | .andps d _ | .andpd d _ | .andnps d _ | .andnpd d _
  | .orps d _ | .orpd d _ | .xorps d _ | .xorpd d _ | .movdqu d _ | .movdqa d _
  | .paddd d _ | .pand d _ | .pandn d _ | .por d _ | .pxor d _ | .pshufb d _
  | .pshufd d _ _ | .palignr d _ _ | .pblendw d _ _ | .vmovdqu d _
  | .vmovdqu32 d _ | .vmovdqa32 d _ | .vpaddd d _ _ | .vprord d _ _ | .vpsrld d _ _
  | .vpternlogd d _ _ _ | .vpshufb d _ _ | .vshufps d _ _ _ | .vpermi2q d _ _
  | .vpermi2d d _ _ | .vinserti64x4 d _ _ _ => some d
  | _ => none

/-- The memory destination of the 128-bit-only vector operations (16 bytes or fewer). -/
def avxDst128 {w : AvxWidth} : AvxOperation w → Option AddrExpr
  | .movss (.mem a) _ | .movsd (.mem a) _ | .sha256rnds2 (.mem a) _ | .sha256msg1 (.mem a) _
  | .sha256msg2 (.mem a) _ => some a
  | _ => none

/-- The memory operands the instruction writes explicitly, with their sizes (an over-estimate
for scalar vector stores). String stores write through `%rdi` and `push`/`call` below `%rsp`;
neither is listed (see `scanInstr`). -/
def memWrites : Instr → List (AddrExpr × Nat)
  | .regular _ w op _ =>
    (match dst op with | some (.mem a) => [(a, w.bytes)] | _ => []) ++
    (match op with | .cmpxchg16b a => [(a, 16)] | _ => [])
  | .avx _ aw op =>
    (match op with
      | .movOut n (.mem a) _ | .vmovOut n (.mem a) _ => [(a, n.bytes)]
      | _ => []) ++
    (match avxDst op with | some (.mem a) => [(a, aw.bytes)] | _ => []) ++
    (avxDst128 op).toList.map (·, 16)

/-! ## The abstract state -/

/-- A stack mark: `%rsp` saved in a frame slot (`movq %rsp, m(%rbp)`), with what was known of
it. -/
structure Mark where
  /-- The slot's offset from the CFA. -/
  slot : Int
  d : Option Nat
  lo : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- Where a frame cell is: at an offset from the CFA, or (at an unknown depth, after a
realignment) at an offset from the current `%rsp`. -/
inductive Loc where
  | cfa (c : Int)
  | sp (o : Int)
  deriving DecidableEq, Repr, Inhabited

/-- What is known of the stack at a program point (see the module documentation). -/
structure St where
  /-- `CFA - %rsp`, when known. -/
  d : Option Nat
  /-- A lower bound on `CFA - %rsp` (equal to `d` when `d` is known), when one is known. -/
  lo : Option Nat
  /-- `%rbp = CFA - 16`, with the caller's `%rbp` saved at `CFA - 16`. -/
  fp : Bool := false
  /-- The caller's `%rbp` is saved at `CFA - 16` (`pushq %rbp` at `d = 8`). -/
  rbpSaved : Bool := false
  /-- The marks known to be intact. -/
  marks : List Mark := []
  /-- A frame slot known to hold the stack-protector guard. -/
  canary : Option Loc := none
  /-- A register known to hold an unsigned value below a bound (the taken side of
  `cmpq $N, %r; jb`). -/
  bound : Option (Reg64 × Nat) := none
  deriving DecidableEq, Repr, Inhabited

/-- The state at a function entry. -/
def St.entry : St := { d := some 8, lo := some 8 }

/-- A known depth. -/
def St.atD (st : St) (k : Nat) : St := { st with d := some k, lo := some k }

/-- An unknown depth with lower bound `lo`. -/
def St.unknownD (st : St) (lo : Option Nat) : St := { st with d := none, lo := lo }

/-- The 8-byte cell at `CFA + c` is known to be at or above `%rsp`. -/
def St.atOrAboveSp (st : St) (c : Int) : Bool :=
  match st.d, st.lo with
  | some k, _ => -(k : Int) ≤ c
  | none, some l => -(l : Int) ≤ c
  | none, none => false

/-- The constant value of an expression. -/
def constNat (e : ConstExpr) : Option Int := (X86.constValue e).map (·.toInt)

/-- `a` is `base + k` for a constant `k`, with no index and no segment. -/
def baseDisp (a : AddrExpr) (base : Reg64) : Option Int :=
  if a.base == some (.reg base) && a.idx.isNone && a.seg.isNone then constNat a.disp else none

/-- `a` uses `base` as its base register (in any form). -/
def usesBase (a : AddrExpr) (base : Reg64) : Bool := a.base == some (.reg base)

/-- The bytes `[off, off + n)` overlap `[lo, lo + 8)`. -/
def overlaps8 (off : Int) (n : Nat) (lo : Int) : Bool := off < lo + 8 && lo < off + n

/-- The CFA offset of a frame address `a` (from `%rsp` at a known depth, or from the frame
pointer). -/
def slotCfa (st : St) (a : AddrExpr) : Option Int :=
  match st.d, baseDisp a .rsp with
  | some k, some off => some (off - k)
  | _, _ => if st.fp then (baseDisp a .rbp).map (· - 16) else none

/-- The location of a frame address: `slotCfa`, else from `%rsp` at an unknown depth. -/
def slotLoc (st : St) (a : AddrExpr) : Option Loc :=
  match slotCfa st a with
  | some c => some (.cfa c)
  | none => if st.d.isNone then (baseDisp a .rsp).map .sp else none

/-- The write of `n` bytes at `a` may hit the 8-byte frame cell at `CFA + c`: from `%rsp` at a
known depth when it overlaps; at an unknown depth unless it lies wholly below the cell for every
depth the lower bound allows; with no bound, always; from the frame pointer when it overlaps; and
whenever `%rsp` (or `%rbp` as frame pointer) is the base of an address that is not a constant
displacement. Writes through other registers are not followed. -/
def mayHit (st : St) (a : AddrExpr) (n : Nat) (c : Int) : Bool :=
  (usesBase a .rsp &&
    match baseDisp a .rsp with
    | none => true
    | some off => match st.d, st.lo with
      | some k, _ => overlaps8 off n ((k : Int) + c)
      | none, some l => !(off + n ≤ (l : Int) + c)
      | none, none => true) ||
  (st.fp && usesBase a .rbp &&
    match baseDisp a .rbp with
    | none => true
    | some off => overlaps8 off n (16 + c))

/-- `mayHit` for a cell at a location; a cell relative to `%rsp` may be hit by any write from
the frame pointer. -/
def mayHitLoc (st : St) (a : AddrExpr) (n : Nat) : Loc → Bool
  | .cfa c => mayHit st a n c
  | .sp o => (usesBase a .rsp && match baseDisp a .rsp with
      | some off => overlaps8 off n o
      | none => true) || (st.fp && usesBase a .rbp)

/-- How an instruction moves `%rsp` for the code after it: not at all (`some 0`, a `call`
included), by a known amount (the depth grows by it), or unknown (`none`). -/
def rspDelta (i : Instr) : Option Int :=
  match i with
  | .regular _ .W64 (.push _) _ => some 8
  | .regular _ .W64 (.pop _) _ => some (-8)
  | .regular _ .W64 (.sub (.reg r) (.imm e)) _ =>
    if reg64 r == some .rsp then constNat e else if (writes i).contains .rsp then none else some 0
  | .regular _ .W64 (.add (.reg r) (.imm e)) _ =>
    if reg64 r == some .rsp then (constNat e).map (- ·) else if (writes i).contains .rsp then none else some 0
  | .regular _ _ (.call ..) _ => some 0
  | _ => if (writes i).contains .rsp then none else some 0

/-- `%r` as a 64-bit register operand. -/
def isReg64 {w : Width} (r : Reg w) (x : Reg64) : Bool := w == .W64 && reg64 r == some x

/-- The marks intact after a write of `n` bytes at `a`. -/
def St.dropMarks (st : St) (a : AddrExpr) (n : Nat) : List Mark :=
  st.marks.filter fun m => !mayHit st a n m.slot

/-- The effect of an instruction that writes `%rsp` (or `%rbp`) on the state: the new state, or
why it is not a frame operation. Instructions that write neither keep the depth. -/
def stackEffect (st : St) (i : Instr) : Except String St :=
  match i with
  | .regular _ .W64 op _ =>
    match op with
    | .push s =>
      let saved := st.d == some 8 && (match s with | .regOrMem (.reg r) => isReg64 r .rbp | _ => false)
      .ok { st with d := st.d.map (· + 8), lo := st.lo.map (· + 8),
                    rbpSaved := st.rbpSaved || saved }
    | .pop d =>
      let isRbp := match d with | .reg r => isReg64 r .rbp | .mem _ => false
      if (match d with | .reg r => isReg64 r .rsp | .mem _ => false) then
        .error "pop %rsp (stack switching)" else
      match st.d, st.lo with
      | some k, _ =>
        if k < 16 then .error "pops the return address" else
        let s := st.atD (k - 8)
        .ok { s with
          fp := (if isRbp then false else st.fp)
          rbpSaved := (if isRbp || k == 16 then false else st.rbpSaved) }
      | none, some l =>
        if l < 16 then .error "pops at an unknown depth that may be the return address" else
        .ok { (st.unknownD (some (l - 8))) with fp := (if isRbp then false else st.fp) }
      | none, none => .error "pops at an unknown stack depth"
    | .leave => if st.fp then .ok { St.entry with canary := none } else .error "leave without a frame pointer"
    | .sub (.reg r) src =>
      if !isReg64 r .rsp then generic st i else
      match src with
      | .imm e => match constNat e with
        | some k =>
          if k ≥ 0 then .ok { st with d := st.d.map (· + k.toNat), lo := st.lo.map (· + k.toNat) }
          else addRsp st (-k).toNat
        | none => .error "subtracts a non-constant immediate from %rsp"
      | .regOrMem (.reg q) =>
        if !st.fp then .error "subtracts a register from %rsp without a frame pointer" else
        -- With `%q` known below a bound (`cmpq $N, %q; jb`), `%rsp` moves down by less than
        -- `N`; otherwise it may move anywhere.
        match st.bound, reg64 q with
        | some (b, _), some q' => if b == q' && isReg64 q q' then .ok (st.unknownD st.lo)
            else .ok (st.unknownD none)
        | _, _ => .ok (st.unknownD none)
      | .regOrMem (.mem _) => .error "subtracts memory from %rsp"
    | .add (.reg r) (.imm e) =>
      if !isReg64 r .rsp then generic st i else
      match constNat e with
      | some k => if k ≥ 0 then addRsp st k.toNat
        else .ok { st with d := st.d.map (· + (-k).toNat), lo := st.lo.map (· + (-k).toNat) }
      | none => .error "adds a non-constant immediate to %rsp"
    | .and (.reg r) (.imm _) =>
      if !isReg64 r .rsp then generic st i else
      -- `%rsp & k ≤ %rsp`: the depth grows by an unknown amount.
      if st.fp then .ok (st.unknownD st.lo) else .error "realigns %rsp without a frame pointer"
    | .lea r a =>
      if !isReg64 r .rsp then generic st i else
      match baseDisp a .rbp with
      | some k =>
        if !st.fp then .error "sets %rsp from %rbp without a frame pointer"
        else if 16 - k < 8 then .error "sets %rsp above the return address"
        else .ok (st.atD (16 - k).toNat)
      | none => .error "sets %rsp by lea other than from the frame pointer (stack switching)"
    | .mov (.reg r) src =>
      if isReg64 r .rsp then
        match src with
        | .regOrMem (.reg q) =>
          if isReg64 q .rbp && st.fp then .ok (st.atD 16)
          else .error "moves a register into %rsp (stack switching)"
        | .regOrMem (.mem a) =>
          -- A release: back to the mark saved in that slot, if it is known.
          if st.fp && (baseDisp a .rbp).isSome then
            match slotCfa st a with
            | some c => match st.marks.find? (·.slot == c) with
              | some m => .ok { st with d := m.d, lo := m.lo }
              | none => .ok (st.unknownD none)
            | none => .ok (st.unknownD none)
          else .error "loads %rsp from memory other than a frame slot (longjmp-like)"
        | .imm _ => .error "moves a constant into %rsp"
      else if isReg64 r .rbp then
        match src with
        | .regOrMem (.reg q) =>
          if isReg64 q .rsp && st.d == some 16 && st.rbpSaved then .ok { st with fp := true }
          else .ok { st with fp := false }
        | _ => .ok { st with fp := false }
      else generic st i
    | _ => generic st i
  | _ => generic st i
where
  addRsp (st : St) (k : Nat) : Except String St :=
    match st.d, st.lo with
    | some d, _ => if d < k + 8 then .error "moves %rsp above the return address"
      else .ok { (st.atD (d - k)) with rbpSaved := st.rbpSaved && d - k ≥ 16 }
    | none, some l => if l < k + 8 then .error "moves %rsp up at an unknown depth"
      else .ok { (st.unknownD (some (l - k))) with rbpSaved := st.rbpSaved && l - k ≥ 16 }
    | none, none => .error "moves %rsp up at an unknown stack depth"
  generic (st : St) (i : Instr) : Except String St :=
    let w := writes i
    if w.contains .rsp then .error "writes %rsp other than by a frame operation (stack switching)"
    else if w.contains .rbp then .ok { st with fp := false }
    else .ok st

/-! ## Program facts -/

/-- The labels that start a function: labels of function, global or weak symbols defined at a
label. -/
def entryLabels (p : Program x86_64) : Std.HashSet Kraken.Label :=
  p.symbols.foldl (init := {}) fun m s =>
    if s.definition matches some (.atLabel ..) && (s.type == .function || s.binding != .local)
    then m.insert s.name else m

/-- The labels defined in a section entry. -/
def entryDefs (sec : Section x86_64) : Std.HashSet Kraken.Label :=
  sec.items.foldl (init := {}) fun m it => match it with
    | .kraken (.label l) => m.insert l
    | _ => m

/-- The labels defined in code sections. -/
def codeLabelSet (p : Program x86_64) : Std.HashSet Kraken.Label :=
  p.sections.foldl (init := {}) fun m s =>
    if s.name.isCode then (entryDefs s).fold (init := m) fun m l => m.insert l else m

/-- The table label of a jump-table dispatch: `jmp *T(,%idx,8)` (absolute entries) or
`leaq T(%rip), %tmp` (the start of the relative form). -/
def tableRef : Instr → Option Kraken.Label
  | .regular _ .W64 (.jmp (.mem a) _) _ =>
    match a.base, a.idx, a.disp, a.seg with
    | none, some ⟨_, .W64⟩, .label t, none => some t
    | _, _, _, _ => none
  | .regular _ .W64 (.lea _ a) _ =>
    match a.base, a.idx, a.disp, a.seg with
    | some .rip, none, .label t, none => some t
    | some .rip, none, .sub (.label t) .after_current_instruction, none => some t
    | _, _, _, _ => none
  | _ => none

/-- The case label of a jump-table entry: `.quad c` (8 bytes), or `.long c + 4k - .` (4 bytes,
at offset `4k` of the table). -/
def tableEntry (k : Nat) : Kraken.Directive Instr ConstExpr → Option Kraken.Label
  | .word 8 (.label c) => some c
  | .word 4 (.sub (.add (.label c) off) .before_current_instruction) =>
    if constNat off == some (4 * k) then some c else none
  | _ => none

/-- The cases of the table at label `t`, with the entry size: the entries right after it, in
any section. `none` when `t` is defined more than once, when the entries do not all have one
size, or when the entries are followed (before the next label) by data that could be read as
further entries (a word, bytes, zeros): the table's extent must be exactly the recognised
entries. -/
def tableCases (p : Program x86_64) (t : Kraken.Label) : Option (List Kraken.Label × Nat) :=
  let found := p.sections.flatMap fun s =>
    let rec go : List (Item x86_64) → List (Option (List (Kraken.Label × Nat)))
      | [] => []
      | .kraken (.label l) :: rest => if l == t then [entries 0 rest] ++ go rest else go rest
      | _ :: rest => go rest
    go s.items
  match found with
  | [some cs] =>
    match cs with
    | [] => none
    | (_, n) :: _ => if cs.all (·.2 == n) then some (cs.map (·.1), n) else none
  | _ => none
where
  entries (k : Nat) : List (Item x86_64) → Option (List (Kraken.Label × Nat))
    | .kraken (.word n e) :: rest => match tableEntry k (.word n e) with
      | some c => (entries (k + 1) rest).map ((c, n) :: ·)
      | none => none
    | .kraken (.byteArray b) :: rest => if b.size == 0 then entries k rest else none
    | .zero n :: rest => if n == 0 then entries k rest else none
    | _ => some []

/-- The relative-form dispatch `leaq T(%rip), %tmp; movslq (%tmp,%idx,4), %idx;
leaq (%tmp,%idx), %idx; jmp *%idx`, from the three instructions before the `jmp *%idx`
(nearest first): the table. -/
def relDispatch (idx : Reg64) : List Instr → Option Kraken.Label
  | .regular _ .W64 (.lea r2 a2) _ :: .regular _ .W64 (.movsx (.reg r1) (.mem a1)) _ :: l :: _ =>
    match tableRef l, l with
    | some t, .regular _ .W64 (.lea rt _) _ =>
      match reg64 rt with
      | some tmp =>
        if isReg64 r2 idx && isReg64 r1 idx &&
          a2.base == some (.reg tmp) && (a2.idx.map (·.reg)) == some idx && a2.seg.isNone &&
            constNat a2.disp == some 0 &&
          a1.base == some (.reg tmp) && (a1.idx.map (·.reg)) == some idx && a1.seg.isNone &&
            constNat a1.disp == some 0 && tmp != idx
        then some t else none
      | none => none
    | _, _ => none
  | _ => none

/-- The jump tables: the labels `T` a dispatch uses (`tableRef`) whose cases are recognised
(`tableCases`), and whose every reference is a dispatch of the table's form: `jmp *T(,%idx,8)`
for 8-byte entries, or `leaq T(%rip), %tmp` followed directly by the rest of the relative
dispatch (`movslq (%tmp,%idx,4), %idx; leaq (%tmp,%idx), %idx; jmp *%idx`) for 4-byte ones.
Any other reference to `T` (a load of an entry, a data word) could compute a case address for
another use, so the table is not recognised and its cases count as taken code addresses. -/
def jumpTables (p : Program x86_64) : Std.HashMap Kraken.Label (List Kraken.Label) :=
  let cand : Std.HashMap Kraken.Label (List Kraken.Label × Nat) :=
    p.sections.foldl (init := {}) fun m s => s.items.foldl (init := m) fun m it =>
      match it with
      | .kraken (.instr i) => match tableRef i with
        | some t => match tableCases p t with
          | some cs => m.insert t cs
          | none => m
        | none => m
      | _ => m
  let bad : Std.HashSet Kraken.Label := p.sections.foldl (init := {}) fun b s =>
    let rec go (b : Std.HashSet Kraken.Label) : List (Item x86_64) → Std.HashSet Kraken.Label
      | [] => b
      | .kraken (.instr i) :: rest =>
        let refs := (X86.instrRefs i).filter cand.contains
        let b := refs.foldl (init := b) fun b t =>
          if validUse t ((cand.get? t).map (·.2)) i rest then b else b.insert t
        go b rest
      | .kraken (.word _ e) :: rest =>
        go ((X86.constRefs e).foldl (init := b) fun b t => if cand.contains t then b.insert t else b) rest
      | _ :: rest => go b rest
    go b s.items
  cand.fold (init := {}) fun m t (cs, _) => if bad.contains t then m else m.insert t cs
where
  /-- The reference to `t` in `i` (followed by `rest`) is a dispatch of the table's form. -/
  validUse (t : Kraken.Label) (size : Option Nat) (i : Instr) (rest : List (Item x86_64)) : Bool :=
    match i, size with
    | .regular _ .W64 (.jmp (.mem _) _) _, some 8 => tableRef i == some t
    | .regular _ .W64 (.lea _ _) _, some 4 =>
      tableRef i == some t &&
      match rest with
      | .kraken (.instr i1) :: .kraken (.instr i2) :: .kraken (.instr i3) :: _ =>
        match i3 with
        | .regular _ .W64 (.jmp (.reg r) _) _ => match reg64 r with
          | some idx => relDispatch idx [i2, i1, i] == some t
          | none => false
        | _ => false
      | _ => false
    | _, _ => false

/-- The address a constant denotes when it is a plain reference to a name: `l`, `l@m`, or the
`%rip`-relative `l - .`, `l@m - .`. -/
def plainRef : ConstExpr → Option Kraken.Label
  | .label l | .sym _ l => some l
  | .sub (.label l) .after_current_instruction | .sub (.sym _ l) .after_current_instruction =>
    some l
  | _ => none

/-- The names a constant refers to, each with whether the constant is that name's plain address
(`plainRef`). In any other expression (an offset, a difference) the name counts as not plain. -/
def constAddrRefs (e : ConstExpr) : List (Kraken.Label × Bool) :=
  match plainRef e with
  | some l => [(l, true)]
  | none => (X86.constRefs e).map (·, false)

/-- The names an instruction refers to other than as a direct branch or call target, with
whether each is a plain address. -/
def addressRefs (i : Instr) : List (Kraken.Label × Bool) :=
  match i with
  | .regular _ _ (.call (.rel _) _) _ | .regular _ _ (.jmp (.rel _) _) _
  | .regular _ _ (.jcc ..) _ | .regular _ _ (.jrcxz _) _ => []
  | _ => (X86.instrConsts i).flatMap (constAddrRefs ·.2)

/-- The code addresses the program takes other than as a recognised jump-table entry that an
indirect call, or an indirect jump at the entry depth, could reach outside a function entry: a
code label that is not a function entry, or any code label in an expression other than its
plain address (`f + 4` is inside `f`). References to recognised tables are dispatches. -/
def strayCodeAddresses (p : Program x86_64) (entries code : Std.HashSet Kraken.Label)
    (tbls : Std.HashMap Kraken.Label (List Kraken.Label)) : List Kraken.Label :=
  let refs := p.sections.flatMap fun s =>
    let rec go (inTable : Option Nat) : List (Item x86_64) → List (Kraken.Label × Bool)
      | [] => []
      | .kraken (.label l) :: rest => go (if tbls.contains l then some 0 else none) rest
      | .kraken (.instr i) :: rest => addressRefs i ++ go none rest
      | .kraken (.word n e) :: rest =>
        match inTable with
        | some k => if (tableEntry k (.word n e)).isSome then go (some (k + 1)) rest
          else constAddrRefs e ++ go none rest
        | none => constAddrRefs e ++ go none rest
      | _ :: rest => go none rest
    go none s.items
  (refs.filter fun (l, plain) => code.contains l && !tbls.contains l &&
    (!plain || !entries.contains l)).map (·.1)

/-- Calls to these never return. -/
def noReturn (l : Kraken.Label) : Bool := l == "__stack_chk_fail"

/-- The label of a direct call or jump target (`l`, `l@PLT`). -/
def relTarget : ConstExpr → Option Kraken.Label
  | .sub (.label l) .after_current_instruction | .label l
  | .sub (.sym .plt l) .after_current_instruction | .sym .plt l => some l
  | _ => none

/-- The direct branch target of an instruction: `(label, conditional)`. -/
def branchTarget : Instr → Option (Kraken.Label × Bool)
  | .regular _ _ (.jcc _ l) _ | .regular _ _ (.jrcxz l) _ => some (l, true)
  | .regular _ _ (.jmp (.rel e) _) _ => (relTarget e).map (·, false)
  | _ => none

/-- The join of two states reaching the same point, field by field; `none` when they conflict
(a different frame-pointer state, or different depths without a frame pointer). -/
def join (a b : St) : Option St :=
  if a.fp != b.fp || a.rbpSaved != b.rbpSaved then none
  else if a.d != b.d && !a.fp then none
  else some {
    d := if a.d == b.d then a.d else none
    lo := match a.lo, b.lo with | some x, some y => some (min x y) | _, _ => none
    fp := a.fp, rbpSaved := a.rbpSaved
    marks := a.marks.filter (b.marks.contains ·)
    canary := if a.canary == b.canary then a.canary else none
    bound := if a.bound == b.bound then a.bound else none }

/-- A label's incoming state: `none` while nothing is known, `some none` on a conflict. -/
abbrev In := Option (Option St)

def joinIn (x : In) (s : St) : In :=
  match x with
  | none => some (some s)
  | some none => some none
  | some (some t) => some (join t s)

/-! ## The stack-protector shape -/

/-- An epilogue instruction between the canary check and `ret`. -/
def epilogueInstr : Instr → Bool
  | .regular _ .W64 (.pop _) _ | .regular _ .W64 .leave _ => true
  | .regular _ .W64 (.add (.reg r) (.imm _)) _ => isReg64 r .rsp
  | .regular _ .W64 (.lea r a) _ => isReg64 r .rsp && (baseDisp a .rbp).isSome
  | .regular _ .W64 (.mov (.reg r) (.regOrMem (.reg q))) _ => isReg64 r .rsp && isReg64 q .rbp
  | _ => false

/-- `a` is the guard, `%fs:0x28`. -/
def isGuard (a : AddrExpr) : Bool :=
  a.seg == some .fs && a.base.isNone && a.idx.isNone && constNat a.disp == some 0x28

/-- The comparison with the guard: `xorq %fs:0x28, %r` or `cmpq %fs:0x28, %r`, giving `r`. -/
def guardCompare : Instr → Option Reg64
  | .regular _ .W64 (.xor (.reg r) (.regOrMem (.mem a))) _ => if isGuard a then reg64 r else none
  | .regular _ .W64 (.cmp (.reg r) (.regOrMem (.mem a))) _ => if isGuard a then reg64 r else none
  | _ => none

/-- A call to `__stack_chk_fail`, direct or through the PLT. -/
def isFailCall : Instr → Bool
  | .regular _ _ (.call (.rel e) _) _ => relTarget e == some "__stack_chk_fail"
  | _ => false

/-- The labels of a section entry whose next instruction is a call to `__stack_chk_fail`. -/
def failLabels (sec : Section x86_64) : Std.HashSet Kraken.Label :=
  let (_, out) := sec.items.foldr (init := (false, ({} : Std.HashSet Kraken.Label)))
    fun it (nextFail, out) => match it with
      | .kraken (.label l) => (nextFail, if nextFail then out.insert l else out)
      | .kraken (.instr i) => (isFailCall i, out)
      | it => if it.zeroSize then (nextFail, out) else (false, out)
  out

/-! ## The scan -/

/-- The facts about the whole program a section scan uses. -/
structure Ctx where
  entries : Std.HashSet Kraken.Label
  code : Std.HashSet Kraken.Label
  tables : Std.HashMap Kraken.Label (List Kraken.Label)
  /-- Some code label that is not a function entry has its address taken. -/
  stray : Bool

/-- Where the canary check before a `ret` has got to (after the last label). -/
inductive Chk where
  | none
  | loaded (r : Reg64)
  | compared
  | checked
  deriving DecidableEq, Inhabited

/-- One pass's state over a section entry. -/
structure Scan where
  cur : Option St := none
  /-- The joined states of the jumps to each label (this pass). -/
  jumps : Std.HashMap Kraken.Label In := {}
  /-- The instructions since the last label, nearest first (at most three kept). -/
  recent : List Instr := []
  /-- `movq %fs:0x28, %r` was the previous instruction. -/
  guardReg : Option Reg64 := none
  /-- The previous instruction was `cmpq $N, %r` (`r`, `N`). -/
  cmp : Option (Reg64 × Nat) := none
  chk : Chk := .none
  issues : Array (Pos × String) := #[]
  prot : Array (Pos × String) := #[]

/-- Record a jump with state `st` to `l`. -/
def Scan.jumpTo (sc : Scan) (l : Kraken.Label) (st : St) : Scan :=
  { sc with jumps := sc.jumps.insert l (joinIn (sc.jumps.getD l none) st) }

/-- One instruction at a known state `st` (shadow-stack part; the protector automaton is
`protStep`). -/
def shstkStep (cx : Ctx) (defs : Std.HashSet Kraken.Label) (pos : Pos) (sc : Scan) (st : St)
    (i : Instr) : Scan :=
  let err (sc : Scan) (w : String) : Scan := { sc with issues := sc.issues.push (pos, w) }
  let local_ (l : Kraken.Label) := defs.contains l && !cx.entries.contains l
  -- Implicit pushes (`push`, `call`) write below `%rsp`: they cannot hit the return address
  -- when the depth is bounded below.
  let pushes := (i matches .regular _ _ (.push _) _) || (i matches .regular _ _ (.call ..) _)
  let sc := if pushes && st.lo.isNone then err sc "pushes at an unknown stack depth" else sc
  -- Explicit stores (a `pop` to memory computes its address after the increment).
  let stW := match i with
    | .regular _ .W64 (.pop (.mem _)) _ =>
      { st with d := st.d.map (· - 8), lo := st.lo.map (· - 8) }
    | _ => st
  let ws := memWrites i
  let sc := if ws.any (fun (a, n) => mayHit stW a n (-8)) then
      err sc "writes the return-address slot, or may (a frame address at an unknown depth)"
    else sc
  -- Canary and marks after the stores.
  let st := ws.foldl (init := st) fun st (a, n) =>
    { st with marks := st.dropMarks a n,
              canary := match st.canary with
                | some c => if mayHitLoc stW a n c then none else some c
                | none => none }
  -- A push or a call (the callee's frame) writes below `%rsp`: only cells known to be at or
  -- above `%rsp` survive.
  let st := if pushes then
      { st with marks := st.marks.filter (st.atOrAboveSp ·.slot),
                canary := match st.canary with
                  | some (.cfa c) => if st.atOrAboveSp c then some (.cfa c) else none
                  | some (.sp o) => if 0 ≤ o then some (.sp o) else none
                  | none => none }
    else st
  match i with
  | .regular _ _ .ret _ =>
    let sc := if st.d == some 8 then sc else err sc "ret with the return address not at %rsp"
    { sc with cur := none }
  | .regular _ _ (.call t _) _ =>
    let st := { st with bound := none }
    match t with
    | .rel e => match relTarget e with
      | some l =>
        if cx.code.contains l && !cx.entries.contains l then
          err { sc with cur := some st } s!"calls {repr l}, a code label that is not a function \
            entry (its return is not known to be balanced)"
        else if noReturn l then { sc with cur := none }
        else { sc with cur := some st }
      | none => err { sc with cur := some st } "a call to an unnamed address"
    | _ =>
      if cx.stray then
        err { sc with cur := some st } "an indirect call, and a code label that is not a \
          function entry has its address taken"
      else { sc with cur := some st }
  | .regular _ _ (.jmp (.rel _) _) _ | .regular _ _ (.jcc ..) _ | .regular _ _ (.jrcxz _) _ =>
    match branchTarget i with
    | some (l, cond) =>
      let stJ := match i, sc.cmp with
        | .regular _ _ (.jcc .c _) _, some (r, n) => { st with bound := some (r, n) }
        | _, _ => st
      let sc :=
        if local_ l then sc.jumpTo l stJ
        else if cx.entries.contains l || !cx.code.contains l then
          if st.d == some 8 then sc
          else err sc s!"jumps to {repr l} (a tail call) with the return address not at %rsp"
        else err sc s!"jumps to {repr l}, a label of another section entry"
      if cond then { sc with cur := some st } else { sc with cur := none }
    | none => err { sc with cur := none } "a relative jump to an unnamed address"
  | .regular _ _ (.jmp t _) _ =>
    -- An indirect jump: a tail call through a pointer at the entry depth, or a recognised
    -- jump-table dispatch, whose cases get this state.
    let table := match t with
      | .mem _ => tableRef i
      | .reg r => match reg64 r with | some x => relDispatch x sc.recent | none => none
      | _ => none
    match table.bind cx.tables.get? with
    | some cases =>
      let sc := cases.foldl (init := sc) fun sc c =>
        if local_ c then sc.jumpTo c st
        else err sc s!"a jump-table case {repr c} outside this section entry or at a function entry"
      { sc with cur := none }
    | none =>
      if st.d != some 8 then
        err { sc with cur := none } "an indirect jump that is not a recognised jump-table dispatch, \
          with the return address not at %rsp"
      else if cx.stray then
        err { sc with cur := none } "an indirect jump, and a code label that is not a function \
          entry has its address taken"
      else { sc with cur := none }
  | _ =>
    -- Taking the return-address slot's address (`leaq 8(%rbp), %r`, or `%rsp` copied at the
    -- entry depth) is how code rewrites its return address.
    let sc := match i with
      | .regular _ .W64 (.lea r a) _ =>
        if !isReg64 r .rsp && slotCfa st a == some (-8) then
          err sc "takes the address of the return-address slot" else sc
      | .regular _ .W64 (.mov (.reg r) (.regOrMem (.reg q))) _ =>
        if !isReg64 r .rsp && isReg64 q .rsp && st.d == some 8 then
          err sc "copies %rsp while it points at the return address" else sc
      | _ => sc
    match stackEffect st i with
    | .error w => err { sc with cur := none } w
    | .ok st' =>
      -- Marks; facts about registers the instruction writes are dropped.
      let st' := match i with
        | .regular _ .W64 (.mov (.mem a) (.regOrMem (.reg r))) _ =>
          if isReg64 r .rsp then match slotCfa st a with
            | some c => { st' with marks := ⟨c, st.d, st.lo⟩ :: st'.marks.filter (·.slot != c) }
            | none => st'
          else st'
        | _ => st'
      -- A canary located from `%rsp` follows `%rsp`; with a known depth it is located from
      -- the CFA.
      let st' := match st'.canary with
        | some (.sp o) => match rspDelta i, st'.d with
          | some δ, some k => { st' with canary := some (.cfa (o + δ - k)) }
          | some δ, none => { st' with canary := some (.sp (o + δ)) }
          | none, _ => { st' with canary := none }
        | _ => st'
      let w := writes i
      let st' := match st'.bound with
        | some (r, _) => if w.contains r then { st' with bound := none } else st'
        | none => st'
      { sc with cur := some st' }

/-- One instruction of the protector automaton, at state `st` (if known). -/
def protStep (fails : Std.HashSet Kraken.Label) (pos : Pos) (sc : Scan) (st : Option St)
    (i : Instr) : Scan :=
  let chk : Chk := match i, sc.chk with
    | .regular _ .W64 (.mov (.reg r) (.regOrMem (.mem a))) _, _ =>
      match st, reg64 r with
      | some st, some x =>
        if isReg64 r x && st.canary.isSome && slotLoc st a == st.canary then .loaded x else .none
      | _, _ => .none
    | _, .loaded x => if guardCompare i == some x then .compared else .none
    | .regular _ _ (.jcc .nz l) _, .compared => if fails.contains l then .checked else .none
    | _, .checked => if epilogueInstr i then .checked else .none
    | _, _ => .none
  match i with
  | .regular _ _ .ret _ =>
    let sc := if sc.chk == .checked then sc
      else { sc with prot := sc.prot.push (pos, "ret without a stack-protector canary check \
        (the canary saved in the frame, compared with %fs:0x28, jne to __stack_chk_fail) \
        before it") }
    { sc with chk := .none }
  | _ => { sc with chk := chk }

/-- The guard store `movq %r, m` right after `movq %fs:0x28, %r`: the slot's location, if it is a
frame slot below the return address. -/
def guardStore (sc : Scan) (st : St) (i : Instr) : Option Loc :=
  match i, sc.guardReg with
  | .regular _ .W64 (.mov (.mem a) (.regOrMem (.reg r))) _, some g =>
    if isReg64 r g then match slotLoc st a with
      | some (.cfa c) => if c + 8 ≤ -8 then some (.cfa c) else none
      | some (.sp o) => match st.lo with
        | some l => if 0 ≤ o && o + 16 ≤ (l : Int) then some (.sp o) else none
        | none => none
      | none => none
    else none
  | _, _ => none

/-- The TLS general-dynamic padding bytes (`X86.tlsSequenceAt`), the only bytes the scan
accepts in executed code. -/
def tlsPadding (items : Array (Item x86_64)) (ii : Nat) (b : ByteArray) : Bool :=
  (b == Emit.gdPrefix && X86.tlsSequenceAt items (ii + 1) .tlsgd) ||
  (b == Emit.gdInfix && ii ≥ 1 && X86.tlsSequenceAt items (ii - 1) .tlsgd)

/-- One pass over a section entry (`si`), with `labelIn`, the joined states of the jumps to each
label found by the previous pass. -/
def scanPass (cx : Ctx) (si : Nat) (sec : Section x86_64) (defs : Std.HashSet Kraken.Label)
    (fails : Std.HashSet Kraken.Label) (labelIn : Std.HashMap Kraken.Label In) : Scan :=
  let items := sec.items.toArray
  sec.items.zipIdx.foldl (init := ({} : Scan)) fun sc (it, ii) =>
    let pos := Pos.item si ii
    let err (sc : Scan) (w : String) : Scan := { sc with issues := sc.issues.push (pos, w) }
    let entry (sc : Scan) : Scan :=
      let sc := match sc.cur with
        | some s => if s.d == some 8 then sc
          else err sc "falls through into a function entry with the return address not at %rsp"
        | none => sc
      { sc with cur := some St.entry, recent := [], guardReg := none, cmp := none, chk := .none }
    match it with
    | .cfi .startproc => entry sc
    | .kraken (.label l) =>
      if cx.entries.contains l then entry sc else
      -- The fall-through state joined with the jumps' (from the previous pass).
      let x : In := match sc.cur with | some s => some (some s) | none => none
      let x : In := match labelIn.getD l none with
        | none => x
        | some none => some none
        | some (some s) => joinIn x s
      let sc := { sc with recent := [], guardReg := none, cmp := none, chk := .none }
      match x with
      | none => { sc with cur := none }
      | some none => err { sc with cur := none } s!"different stack states reach the label {repr l}"
      | some (some s) => { sc with cur := some s }
    | .kraken (.instr i) =>
      let sc' := protStep fails pos sc sc.cur i
      let sc' := match sc.cur with
        | none =>
          -- Unreachable: no `ret`, no change of `%rsp`.
          if i matches .regular _ _ .ret _ then err sc' "ret at an unknown stack depth"
          else if (writes i).contains .rsp && !(i matches .regular _ _ (.call ..) _) then
            err sc' "moves %rsp at an unknown stack depth"
          else sc'
        | some st =>
          let sc' := shstkStep cx defs pos sc' st i
          match guardStore sc st i, sc'.cur with
          | some c, some st' => { sc' with cur := some { st' with canary := some c } }
          | _, _ => sc'
      let guardReg := match i with
        | .regular _ .W64 (.mov (.reg r) (.regOrMem (.mem a))) _ => if isGuard a then reg64 r else none
        | _ => none
      let cmp := match i with
        | .regular _ .W64 (.cmp (.reg r) (.imm e)) _ =>
          match reg64 r, constNat e with
          | some x, some n => if isReg64 r x && n ≥ 0 then some (x, n.toNat) else none
          | _, _ => none
        | _ => none
      { sc' with recent := (i :: sc.recent).take 3, guardReg, cmp }
    | .kraken (.byteArray b) =>
      if b.size == 0 || sc.cur.isNone || tlsPadding items ii b then sc
      else err { sc with chk := .none } "executes bytes the check cannot interpret"
    | .kraken (.word ..) =>
      if sc.cur.isNone then sc else err { sc with chk := .none } "executes a data word"
    | .zero n =>
      if n == 0 || sc.cur.isNone then sc else err { sc with chk := .none } "executes zero bytes"
    | _ => sc

/-- The final pass over one section entry: passes until the jumps' states are stable, or an
issue if they do not stabilise within the fuel. -/
def sectionScan (cx : Ctx) (si : Nat) (sec : Section x86_64) : Scan :=
  let defs := entryDefs sec
  let fails := failLabels sec
  go defs fails (8 * defs.size + 8) {}
where
  go (defs fails : Std.HashSet Kraken.Label) :
      Nat → Std.HashMap Kraken.Label In → Scan
    | 0, labelIn =>
      let r := scanPass cx si sec defs fails labelIn
      { r with issues := r.issues.push (.item si 0, "the stack analysis did not converge") }
    | fuel + 1, labelIn =>
      let r := scanPass cx si sec defs fails labelIn
      let next := r.jumps.fold (init := labelIn) fun m l x =>
        match x with
        | none => m
        | some none => m.insert l (some none)
        | some (some s) => m.insert l (joinIn (m.getD l none) s)
      let same := next.size == labelIn.size &&
        next.toList.all fun (l, x) => labelIn.getD l none == x
      if same then r else go defs fails fuel next

/-- The program facts. -/
def Ctx.of (p : Program x86_64) : Ctx :=
  let entries := entryLabels p
  let code := codeLabelSet p
  let tbls := jumpTables p
  { entries, code, tables := tbls, stray := !(strayCodeAddresses p entries code tbls).isEmpty }

/-- The final scans of the code section entries. -/
def scans (p : Program x86_64) : List Scan :=
  let cx := Ctx.of p
  p.sections.zipIdx.filterMap fun (s, si) =>
    if s.name.isCode then some (sectionScan cx si s) else none

/-- **Shadow-stack issues** of a program (see the module documentation): empty exactly when the
check finds every function shadow-stack compatible. -/
def shstkIssues (p : Program x86_64) : List (Pos × String) :=
  (scans p).flatMap (·.issues.toList)

/-- The object may declare SHSTK. -/
def shstkCompatible (p : Program x86_64) : Bool := (shstkIssues p).isEmpty

/-- **Stack-protector issues**: the `ret`s of code sections not guarded by a canary check (see
the module documentation). -/
def protectorIssues (p : Program x86_64) : List (Pos × String) :=
  (scans p).flatMap (·.prot.toList)

end LeanX86Asm.Hardening
