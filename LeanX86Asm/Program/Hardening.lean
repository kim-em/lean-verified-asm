/-
Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
Released under the MIT licence, see the LICENSE file.
-/
module

public import LeanX86Asm.Program.LandingPads

/-!
# Hardening checks: shadow-stack compatibility and the stack-protector shape

**Shadow stacks** (CET SHSTK). With a shadow stack, every `call` also pushes its return address
on a second stack the program cannot write, and every `ret` faults unless the return address it
pops from `%rsp` equals the shadow stack's. The `.note.gnu.property` note declares SHSTK only
when every function in the object is *shadow-stack compatible*: it returns only to the address
its caller pushed. `shstkIssues` establishes this conservatively, by an abstract interpretation
of `%rsp` (and the frame pointer) over each code section entry, in program order:

* The state is `d`, the distance from `%rsp` up to the CFA (the caller's `%rsp`, just above the
  return address), when it is known, and whether `%rbp` holds `CFA - 16` with the caller's
  `%rbp` saved there (a frame pointer). At a function entry (a label of a function or global
  symbol in code, or a `.cfi_startproc`) the state is `d = 8`, no frame pointer.
* `%rsp` may change only by the frame's own operations: `push`/`pop` (`d ± 8`; a `pop` at
  `d = 8` would pop the return address), `subq`/`addq $imm, %rsp` (`d` stays at least 8),
  and, with a frame pointer, `andq $imm, %rsp`, `subq %reg, %rsp` and `movq m(%rbp), %rsp`
  (realignment and the dynamic area: `d` becomes unknown), `leaq k(%rbp), %rsp`,
  `movq %rbp, %rsp` and `leave` (`d` known again). Any other write of `%rsp` (a `mov` or
  `xchg` into it, arithmetic from a register without a frame pointer, a `pop %rsp`) is a stack
  switch or a `longjmp`-like pattern, and makes the function incompatible.
* `ret` is allowed only at `d = 8`: the return address the caller pushed is at `%rsp`. This
  excludes `push`+`ret` (at `d = 16`) and returning past a frame that was not torn down. A jump
  out of the section entry, to a function entry, or to a symbol (a tail call) needs `d = 8`
  too.
* No instruction may write the return-address slot (`CFA - 8`) through `%rsp` (at a known `d`)
  or `%rbp` (with a frame pointer).
* Control flow: the state at a label is the fall-through state, which must agree with every
  direct `jmp`/`jcc`/`jrcxz` to the label, earlier or later; a label reached only by an indirect
  `jmp` (a jump-table case) takes the state of the indirect `jmp`s before it. Code at an unknown
  state (unreachable by fall-through, at no entry, no jump known) may not `ret` or move `%rsp`.

The check is syntactic: a store through a pointer register that happens to hit the return
address (a buffer overflow) is not visible to it. That is what the shadow stack itself catches,
by faulting at the `ret`.

**The stack protector** (`protectorIssues`, for `--stack-protector`). Every `ret` in a code
section must be preceded, after the last label before it, by a canary check
`movq m, %r; xorq %fs:0x28, %r; jne L` (or `cmpq %fs:0x28, %r`) followed only by the epilogue
(`pop`, `addq $imm, %rsp`, `leaq k(%rbp), %rsp`, `movq %rbp, %rsp`, `leave`), where `L` is a
label of the same section entry whose next instruction is `call __stack_chk_fail` (direct or
through the PLT). `Frame.functionWith` emits exactly this for a protected frame. Jumps out of a
function (tail calls) are not checked; the frame layer emits none.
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

/-- The memory operand the instruction writes, if any (explicit destinations only: string
stores write through `%rdi`, which this check does not follow). -/
def memWrite : Instr → Option (AddrExpr × Nat)
  | .regular _ w op _ => match dst op with
    | some (.mem a) => some (a, w.bytes)
    | _ => none
  | .avx _ _ op => match op with
    | .movOut n (.mem a) _ | .vmovOut n (.mem a) _ => some (a, n.bytes)
    | _ => none

/-! ## The abstract state -/

/-- What is known of the stack at a program point (see the module documentation). -/
structure St where
  /-- `CFA - %rsp`, when known. -/
  d : Option Nat
  /-- `%rbp = CFA - 16`, with the caller's `%rbp` saved at `CFA - 16`. -/
  fp : Bool := false
  /-- The caller's `%rbp` is saved at `CFA - 16` (`pushq %rbp` at `d = 8`). -/
  rbpSaved : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The state at a function entry. -/
def St.entry : St := { d := some 8 }

/-- The constant value of an expression. -/
def constNat (e : ConstExpr) : Option Int := (X86.constValue e).map (·.toInt)

/-- `a` is `base + k` for a constant `k`, with no index and no segment. -/
def baseDisp (a : AddrExpr) (base : Reg64) : Option Int :=
  if a.base == some (.reg base) && a.idx.isNone && a.seg.isNone then constNat a.disp else none

/-- The bytes `[off, off + n)` overlap `[lo, lo + 8)`. -/
def overlaps8 (off : Int) (n : Nat) (lo : Int) : Bool := off < lo + 8 && lo < off + n

/-- The write `(a, n)` may hit the return-address slot `CFA - 8`, which is at `%rsp + (d - 8)`
and, with a frame pointer, at `%rbp + 8`. -/
def hitsRetSlot (st : St) (a : AddrExpr) (n : Nat) : Bool :=
  (match st.d, baseDisp a .rsp with
    | some d, some off => overlaps8 off n ((d : Int) - 8)
    | _, _ => false) ||
  (st.fp && match baseDisp a .rbp with
    | some off => overlaps8 off n 8
    | none => false)

/-- `%r` as a 64-bit register operand. -/
def isReg64 {w : Width} (r : Reg w) (x : Reg64) : Bool := w == .W64 && reg64 r == some x

/-- The effect of an instruction that writes `%rsp` (or `%rbp`) on the state: the new state, or
why it is not a frame operation. Instructions that write neither are handled by the caller. -/
def stackEffect (st : St) (i : Instr) : Except String St :=
  match i with
  | .regular _ .W64 op _ =>
    match op with
    | .push s =>
      let saved := st.d == some 8 && (match s with | .regOrMem (.reg r) => isReg64 r .rbp | _ => false)
      .ok { st with d := st.d.map (· + 8), rbpSaved := st.rbpSaved || saved }
    | .pop d =>
      match d with
      | .reg r =>
        if isReg64 r .rsp then .error "pop %rsp (stack switching)" else
        let isRbp := isReg64 r .rbp
        match st.d with
        | some k =>
          if k < 16 then .error "pops the return address" else
          .ok { d := some (k - 8), fp := if isRbp then false else st.fp,
                rbpSaved := if isRbp || k == 16 then false else st.rbpSaved }
        | none => .ok { st with fp := if isRbp then false else st.fp }
      | .mem _ => match st.d with
        | some k => if k < 16 then .error "pops the return address" else .ok { st with d := some (k - 8) }
        | none => .ok st
    | .leave => if st.fp then .ok St.entry else .error "leave without a frame pointer"
    | .sub (.reg r) src =>
      if !isReg64 r .rsp then rbpWrite st i else
      match src with
      | .imm e => match constNat e with
        | some k =>
          if k ≥ 0 then .ok { st with d := st.d.map (· + k.toNat) }
          else addRsp st (-k).toNat
        | none => .error "subtracts a non-constant immediate from %rsp"
      | .regOrMem (.reg _) =>
        if st.fp then .ok { st with d := none } else .error "subtracts a register from %rsp without a frame pointer"
      | .regOrMem (.mem _) => .error "subtracts memory from %rsp"
    | .add (.reg r) (.imm e) =>
      if !isReg64 r .rsp then rbpWrite st i else
      match constNat e with
      | some k => if k ≥ 0 then addRsp st k.toNat else .ok { st with d := st.d.map (· + (-k).toNat) }
      | none => .error "adds a non-constant immediate to %rsp"
    | .and (.reg r) (.imm _) =>
      if !isReg64 r .rsp then rbpWrite st i else
      if st.fp then .ok { st with d := none } else .error "realigns %rsp without a frame pointer"
    | .lea r a =>
      if !isReg64 r .rsp then rbpWrite st i else
      match baseDisp a .rbp with
      | some k =>
        if !st.fp then .error "sets %rsp from %rbp without a frame pointer"
        else if 16 - k < 8 then .error "sets %rsp above the return address"
        else .ok { st with d := some (16 - k).toNat }
      | none => .error "sets %rsp by lea other than from the frame pointer (stack switching)"
    | .mov (.reg r) src =>
      if isReg64 r .rsp then
        match src with
        | .regOrMem (.reg q) =>
          if isReg64 q .rbp && st.fp then .ok { st with d := some 16 }
          else .error "moves a register into %rsp (stack switching)"
        | .regOrMem (.mem a) =>
          if st.fp && (baseDisp a .rbp).isSome then .ok { st with d := none }
          else .error "loads %rsp from memory other than a frame slot (longjmp-like)"
        | .imm _ => .error "moves a constant into %rsp"
      else if isReg64 r .rbp then
        match src with
        | .regOrMem (.reg q) =>
          if isReg64 q .rsp && st.d == some 16 && st.rbpSaved then .ok { st with fp := true }
          else .ok { st with fp := false }
        | _ => .ok { st with fp := false }
      else rbpWrite st i
    | _ => generic st i
  | _ => generic st i
where
  addRsp (st : St) (k : Nat) : Except String St :=
    match st.d with
    | some d => if d < k + 8 then .error "moves %rsp above the return address"
      else .ok { st with d := some (d - k), rbpSaved := st.rbpSaved && d - k ≥ 16 }
    | none => if st.fp then .ok st else .error "moves %rsp up at an unknown depth"
  rbpWrite (st : St) (i : Instr) : Except String St := generic st i
  generic (st : St) (i : Instr) : Except String St :=
    let w := writes i
    if w.contains .rsp then .error "writes %rsp other than by a frame operation (stack switching)"
    else if w.contains .rbp then .ok { st with fp := false }
    else .ok st

/-- What a control transfer leaves: `none` when the next item is not reached by fall-through. -/
inductive Flow where
  | next (st : St)
  | stop
  deriving Inhabited

/-! ## The scan -/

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

/-- The direct branch target of an instruction: `(label, conditional)`. -/
def branchTarget : Instr → Option (Kraken.Label × Bool)
  | .regular _ _ (.jcc _ l) _ | .regular _ _ (.jrcxz l) _ => some (l, true)
  | .regular _ _ (.jmp (.rel e) _) _ => match e with
    | .sub (.label l) .after_current_instruction => some (l, false)
    | .label l => some (l, false)
    | _ => none
  | _ => none

/-- The join of two states reaching the same point: equal states, or two frame-pointer states
that differ only in the depth (a loop that moves `%rsp`, say), which join to an unknown depth.
`none` when they conflict. -/
def join (a b : St) : Option St :=
  if a == b then some a
  else if a.fp && b.fp && a.rbpSaved == b.rbpSaved then some { a with d := none }
  else none

/-- A label's incoming state: `none` while nothing is known, `some none` on a conflict. -/
abbrev In := Option (Option St)

def joinIn (x : In) (s : St) : In :=
  match x with
  | none => some (some s)
  | some none => some none
  | some (some t) => some (join t s)

/-- One pass's state over a section entry. -/
structure Scan where
  cur : Option St := none
  /-- The joined states of the direct jumps to each label (this pass). -/
  jumps : Std.HashMap Kraken.Label In := {}
  /-- The joined state of the indirect `jmp`s since the last entry. -/
  indirect : In := none
  issues : Array (Pos × String) := #[]

/-- One pass over a section entry (`si`), with `labelIn`, the joined states of the jumps to each
label found by the previous pass. `entries` are the function entries, `defs` the labels of this
entry. -/
def scanPass (si : Nat) (sec : Section x86_64) (entries defs : Std.HashSet Kraken.Label)
    (labelIn : Std.HashMap Kraken.Label In) : Scan :=
  sec.items.zipIdx.foldl (init := ({} : Scan)) fun sc (it, ii) =>
    let pos := Pos.item si ii
    let err (sc : Scan) (w : String) : Scan := { sc with issues := sc.issues.push (pos, w) }
    match it with
    | .cfi .startproc => { sc with cur := some St.entry, indirect := none }
    | .kraken (.label l) =>
      if entries.contains l then { sc with cur := some St.entry, indirect := none } else
      -- The fall-through state joined with the jumps' (from the previous pass); a label reached
      -- only by indirect jumps takes their state.
      let x : In := match sc.cur with | some s => some (some s) | none => none
      let x : In := match labelIn.getD l none with
        | none => x
        | some none => some none
        | some (some s) => joinIn x s
      let x : In := if x.isNone then sc.indirect else x
      match x with
      | none => { sc with cur := none }
      | some none => err { sc with cur := none } s!"different stack states reach the label {repr l}"
      | some (some s) => { sc with cur := some s }
    | .kraken (.instr i) =>
      match sc.cur with
      | none =>
        -- Unknown state: no `ret`, no change of `%rsp`.
        if i matches .regular _ _ .ret _ then err sc "ret at an unknown stack depth"
        else if (writes i).contains .rsp && !(i matches .regular _ _ (.call ..) _) then
          err sc "moves %rsp at an unknown stack depth"
        else sc
      | some st =>
        let sc := match memWrite i with
          | some (a, n) => if hitsRetSlot st a n then err sc "writes the return-address slot" else sc
          | none => sc
        match i with
        | .regular _ _ .ret _ =>
          let sc := if st.d == some 8 then sc else err sc "ret with the return address not at %rsp"
          { sc with cur := none }
        | .regular _ _ (.call ..) _ => sc
        | .regular _ _ (.jmp (.rel _) _) _ | .regular _ _ (.jcc ..) _
        | .regular _ _ (.jrcxz _) _ =>
          match branchTarget i with
          | some (l, cond) =>
            let local_ := defs.contains l && !entries.contains l
            let sc :=
              if !local_ then
                if st.d == some 8 then sc
                else err sc s!"jumps to {repr l} (a tail call) with the return address not at %rsp"
              else { sc with jumps := sc.jumps.insert l (joinIn (sc.jumps.getD l none) st) }
            if cond then sc else { sc with cur := none }
          | none => err { sc with cur := none } "a relative jump to an unnamed address"
        | .regular _ _ (.jmp _ _) _ =>
          -- An indirect jump: a jump-table dispatch, or a tail call through a pointer.
          { sc with cur := none, indirect := joinIn sc.indirect st }
        | _ =>
          match stackEffect st i with
          | .ok st' => { sc with cur := some st' }
          | .error w => err { sc with cur := none } w
    | _ => sc

/-- The shadow-stack issues of one section entry: passes until the jumps' states are stable
(each pass can only lose information at a label, so this takes at most three passes per label),
then the issues of the last pass. -/
def sectionIssues (si : Nat) (sec : Section x86_64) (entries defs : Std.HashSet Kraken.Label) :
    Array (Pos × String) :=
  go (3 * defs.size + 2) {}
where
  go : Nat → Std.HashMap Kraken.Label In → Array (Pos × String)
    | 0, labelIn => (scanPass si sec entries defs labelIn).issues
    | fuel + 1, labelIn =>
      let r := scanPass si sec entries defs labelIn
      let next := r.jumps.fold (init := labelIn) fun m l x =>
        match x with
        | none => m
        | some none => m.insert l (some none)
        | some (some s) => m.insert l (joinIn (m.getD l none) s)
      let same := next.size == labelIn.size &&
        next.toList.all fun (l, x) => labelIn.getD l none == x
      if same then r.issues else go fuel next

/-- **Shadow-stack issues** of a program (see the module documentation): empty exactly when the
check finds every function shadow-stack compatible. -/
def shstkIssues (p : Program x86_64) : List (Pos × String) :=
  let entries := entryLabels p
  (p.sections.zipIdx.flatMap fun (s, si) =>
    if s.name.isCode then (sectionIssues si s entries (entryDefs s)).toList else [])

/-- The object may declare SHSTK. -/
def shstkCompatible (p : Program x86_64) : Bool := (shstkIssues p).isEmpty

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
  | .regular _ _ (.call (.rel e) _) _ =>
    match e with
    | .sub (.label "__stack_chk_fail") .after_current_instruction
    | .sub (.sym .plt "__stack_chk_fail") .after_current_instruction
    | .label "__stack_chk_fail" | .sym .plt "__stack_chk_fail" => true
    | _ => false
  | _ => false

/-- The labels of a section entry whose next instruction is a call to `__stack_chk_fail`. -/
def failLabels (sec : Section x86_64) : Std.HashSet Kraken.Label :=
  let (_, out) := sec.items.foldr (init := (false, ({} : Std.HashSet Kraken.Label)))
    fun it (nextFail, out) => match it with
      | .kraken (.label l) => (nextFail, if nextFail then out.insert l else out)
      | .kraken (.instr i) => (isFailCall i, out)
      | it => if it.zeroSize then (nextFail, out) else (false, out)
  out

/-- Walking back from a `ret` (items before it, nearest first): the epilogue, then
`jne fail`, then the comparison with the guard, all after the last label. -/
def guardedBefore (fails : Std.HashSet Kraken.Label) (before : List (Item x86_64)) : Bool :=
  let instrs := before.takeWhile (fun it => !(it matches .kraken (.label _)))
  let is := instrs.filterMap fun | .kraken (.instr i) => some i | _ => none
  match is.dropWhile epilogueInstr with
  | .regular _ _ (.jcc .nz l) _ :: c :: _ => fails.contains l && (guardCompare c).isSome
  | _ => false

/-- **Stack-protector issues**: the `ret`s of code sections not guarded by a canary check (see
the module documentation). -/
def protectorIssues (p : Program x86_64) : List (Pos × String) :=
  p.sections.zipIdx.flatMap fun (s, si) =>
    if !s.name.isCode then [] else
    let fails := failLabels s
    let (_, out) := s.items.zipIdx.foldl (init := (([] : List (Item x86_64)), ([] : List (Pos × String))))
      fun (before, out) (it, ii) =>
        let out := match it with
          | .kraken (.instr (.regular _ _ .ret _)) =>
            if guardedBefore fails before then out
            else out ++ [(.item si ii, "ret without a stack-protector canary check before it")]
          | _ => out
        (it :: before, out)
    out

end LeanX86Asm.Hardening
