/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Asm.Atomic.Mapping

/-!
# The write matrix and the shape analyzer

Step 20.22's computable half: what every roster row's code writes, and a traversal of the shape
table (`AArch64Asm.Atomic.Mapping`) that finds it. `AArch64Asm.Atomic.Effects` proves the
traversal sound over Kraken's raw effects, and `AArch64Asm.Atomic.EffectsCheck` checks, by
kernel reduction, that it meets the matrix on every roster row.

* **The write matrix** (`matrix`, `matrix16`): each row's exits, written from the key alone
  (docs/ASM-aarch64.md, "Note for step 20.22 (the write matrix, proved)"), with none of
  `Code.lean`'s selection and none of the analyzer: the performed writes by role, in order
  (`Wr`), the monitor at the exit (`AMon`), and, where the row sets them, the flag in `Res`
  and Z.
* **The analyzer** (`analyze`): a traversal of a shape's lines over a lean abstract state
  (`AState`: the line, the writes so far, the monitor, the status register, Z and `Res`), from a
  configuration (`Cfg`: whether the row has an object and a slot, and its width), which every
  access line must match. Three value-correlated sequences are one abstract edge each
  (`Macro`): the `ldp`-seeded `casp` loop (one object write, Z set, the back edge not taken),
  and the two compare-exchange heads, `ldr; mov; cas; cmp` and `ldp; mov; mov; casp; cmp; ccmp`
  (Z set exactly on a match). A line the analyzer does not support, or a state it does not
  (a store-exclusive without the reservation, a `cbnz` on an unknown status), stops it.
* **The certificate** (`Closed`): the entry state is in the explored set, and every non-final
  state's successors are supported and in it. Soundness rests on this alone; `explore` only
  proposes the set, and running out of fuel fails the check (`analyze` is `none`).
-/

@[expose] public section

namespace AArch64Asm.Atomic.Mapping

open VerifiedAsm.Atomic

/-! ## The write matrix -/

/-- A performed write, by role: the object, a narrow slot, a 16-byte slot's halves. -/
inductive Wr where
  | obj | slot | slotLo | slotHi
  deriving DecidableEq, Repr

/-- The monitor, abstractly: the entry's, the block's own reservation of the object, or open. -/
inductive AMon where
  | entry | resv | opened
  deriving DecidableEq, Repr

/-- **An exit**: the performed writes in order, the monitor, and, where stated, the flag in `Res`
and the Z flag (`none`: not stated). -/
structure AExit where
  log : List Wr
  mon : AMon
  res : Option Bool := none
  z : Option Bool := none
  deriving DecidableEq, Repr

/-- **The narrow write matrix**, from the key: loads and fences write nothing; a store and an
LSE read-modify-write write the object once, keeping the monitor; a baseline loop writes it once
and opens the monitor. A compare-exchange matches (object written, `Res` 1, Z set) or mismatches
(`Res` 0, Z clear): on `lse` the slot is written under both write-back choices, the object only
under write-back; on the baseline path the slot is written and the reservation stays set, and a
weak one may also fail spuriously (the slot written, the monitor open, Z set). -/
def matrix (k : Key) : List AExit :=
  let lse := k.path.lse
  match k.op with
  | .load | .fence => [{ log := [], mon := .entry }]
  | .store => [{ log := [.obj], mon := .entry }]
  | .exchange => [{ log := [.obj], mon := if lse then .entry else .opened }]
  | .fetch op => [{ log := [.obj], mon := if lse && op != .nand then .entry else .opened }]
  | .casStrong | .casWeak =>
    if lse then
      [{ log := [.obj], mon := .entry, res := some true, z := some true },
       { log := [.slot], mon := .entry, res := some false, z := some false },
       { log := [.obj, .slot], mon := .entry, res := some false, z := some false }]
    else
      [{ log := [.obj], mon := .opened, res := some true, z := some true },
       { log := [.slot], mon := .resv, res := some false, z := some false }] ++
      (if k.op = .casWeak then
        [{ log := [.slot], mon := .opened, res := some false, z := some true }] else [])

/-- **The 16-byte write matrix**: a baseline row's passing `stxp` writes the object once (a
load writes back what it read) and opens the monitor, and a compare-exchange mismatch then
writes the slot's two halves; an `lse` row's one `casp` iteration writes the object once, a
single-`casp` load writes it unless it mismatches without write-back, and a compare-exchange
mismatch writes the slot's halves under both write-back choices. -/
def matrix16 (k : Key16) : List AExit :=
  let lse := k.path.lse
  match k.op with
  | .load =>
    if lse then [{ log := [.obj], mon := .entry }, { log := [], mon := .entry }]
    else [{ log := [.obj], mon := .opened }]
  | .store | .exchange | .fetch _ => [{ log := [.obj], mon := if lse then .entry else .opened }]
  | .casStrong | .casWeak =>
    if lse then
      [{ log := [.obj], mon := .entry, res := some true, z := some true },
       { log := [.slotLo, .slotHi], mon := .entry, res := some false, z := some false },
       { log := [.obj, .slotLo, .slotHi], mon := .entry, res := some false, z := some false }]
    else
      [{ log := [.obj], mon := .opened, res := some true, z := some true },
       { log := [.obj, .slotLo, .slotHi], mon := .opened, res := some false, z := some false }]

/-! ## The configuration -/

/-- The size of a row's object: a narrow width, or 16 bytes. -/
inductive Size where
  | narrow (w : Width)
  | wide
  deriving DecidableEq, Repr

/-- What a row's memory is: an object (all but a fence), a slot (a compare-exchange), the size. -/
structure Cfg where
  obj : Bool
  slot : Bool
  sz : Size
  deriving DecidableEq, Repr

/-- A narrow key's configuration. -/
def cfgOf (k : Key) : Cfg :=
  { obj := k.op != .fence, slot := k.op == .casStrong || k.op == .casWeak,
    sz := .narrow (k.width.getD .b8) }

/-- A 16-byte key's configuration. -/
def cfg16Of (k : Key16) : Cfg :=
  { obj := true, slot := k.op == .casStrong || k.op == .casWeak, sz := .wide }

/-! ## The analyzer -/

/-- **A lean abstract state** at line `pc`: the performed writes, the monitor, the status
register (`some false`: 0, `some true`: 1), Z and the `Res` flag (`none`: not known). -/
structure AState where
  pc : Nat
  log : List Wr
  mon : AMon
  st : Option Bool
  z : Option Bool
  res : Option Bool
  deriving DecidableEq, Repr

/-- The entry state. -/
def entry : AState := { pc := 0, log := [], mon := .entry, st := none, z := none, res := none }

/-- **The value-correlated sequences**, each one abstract edge. -/
inductive Macro where
  /-- `ldp P, [A]; R:; mov Cpy, P` (both halves)`; upd; casp P, N, [A]; cmp/ccmp P, Cpy; b.ne R`,
  `len` lines: one object write, Z set, the back edge not taken. -/
  | caspLoop (len : Nat)
  /-- `ldp Exp, [E]; mov Obs, Exp` (both halves)`; casp Obs, D, [A]; cmp/ccmp Obs, Exp`. -/
  | caspHead16
  /-- `ldr Exp, [E]; mov Obs, Exp; cas Obs, D, [A]; cmp Obs, Exp`, at one width. -/
  | casHead
  deriving DecidableEq, Repr

/-- A macro's number of lines. -/
def Macro.len : Macro → Nat
  | .caspLoop n => n | .caspHead16 => 6 | .casHead => 4

/-- A `casp` loop's update line: the 16-byte operation into `Tmp`'s halves. -/
def updLine : Line → Bool
  | .alu op .W64 (.lo .Tmp) (.lo .Res) (.lo .V) | .alu op .W64 (.hi .Tmp) (.hi .Res) (.hi .V) =>
    op == .adds || op == .adc || op == .subs || op == .sbc || op == .and || op == .orr ||
      op == .eor
  | .mvn .W64 (.lo .Tmp) (.lo .Tmp) | .mvn .W64 (.hi .Tmp) (.hi .Tmp) => true
  | _ => false

/-- The `casp` loop's tail, after the update: `casp P, N, [A]; cmp/ccmp P, Cpy; b.ne R`. -/
def caspTail (P N : Role) : Line → Line → Line → Line → Bool
  | .casp _ _ P' N' (.x .A), .cmp .b8 (.lo P₁) (.lo .Cpy), .ccmp (.hi P₂) (.hi .Cpy),
      .bcond .NE .R => P' == P && N' == N && P₁ == P && P₂ == P
  | _, _, _, _ => false

/-- **The macro starting at line `pc`**, by pattern, under the configuration: the narrow head at
the configuration's width throughout, the 16-byte ones at 16 bytes. -/
def macroAt (cfg : Cfg) (sh : Shape) (pc : Nat) : Option Macro :=
  match sh.drop pc with
  | .ldr w (.x .Exp) (.x .E) :: .mov rw' (.x .Obs) (.x .Exp)
      :: .cas w' _ _ (.x .Obs) (.x .D) (.x .A) :: .cmp w'' (.x .Obs) (.x .Exp) :: _ =>
    if cfg.obj && cfg.slot && cfg.sz == .narrow w && w' == w && w'' == w && rw' == rw w then
      some .casHead
    else none
  | .ldp .Exp (.x .E) :: .mov .W64 (.lo .Obs) (.lo .Exp) :: .mov .W64 (.hi .Obs) (.hi .Exp)
      :: .casp _ _ .Obs .D (.x .A) :: .cmp .b8 (.lo .Obs) (.lo .Exp) :: .ccmp (.hi .Obs) (.hi .Exp)
      :: _ =>
    if cfg.obj && cfg.slot && cfg.sz == .wide then some .caspHead16 else none
  | .ldp P (.x .A) :: .label .R :: .mov .W64 (.lo .Cpy) (.lo P₁) :: .mov .W64 (.hi .Cpy) (.hi P₂)
      :: rest =>
    let upd := rest.takeWhile updLine
    match rest.drop upd.length with
    | c :: k :: k' :: b :: _ =>
      match c with
      | .casp _ _ _ N _ =>
        if cfg.obj && cfg.sz == .wide && P₁ == P && P₂ == P && (P == .Res || P == .Obs) &&
            (N == .V || N == .Tmp) && caspTail P N c k k' b &&
            !(sh.take pc ++ sh.drop (pc + 8 + upd.length)).contains (.label .R) then
          some (.caspLoop (4 + upd.length + 4))
        else none
      | _ => none
    | _ => none
  | _ => none

/-- A macro's abstract outcomes. The LSE macros keep the monitor and the status register; the
heads' outcomes are the match (object written, Z set) and the mismatch under both write-back
choices (Z clear). -/
def Macro.post (a : AState) : Macro → List AState
  | .caspLoop n => [{ a with pc := a.pc + n, log := a.log ++ [.obj], z := some true, res := none }]
  | m =>
    [{ a with pc := a.pc + m.len, log := a.log ++ [.obj], z := some true },
     { a with pc := a.pc + m.len, log := a.log ++ [.obj], z := some false },
     { a with pc := a.pc + m.len, z := some false }]

/-- The line index of a label. -/
def labelAt (sh : Shape) (l : Lbl) : Option Nat := sh.findIdx? (· == .label l)

/-- Forget what a line overwrites: the status register and `Res` if it writes them, Z if it
sets the flags. -/
def AState.clob (a : AState) (l : Line) : AState :=
  { a with st := if l.writes.contains (.x .St) then none else a.st,
           res := if l.writes.contains (.x .Res) then none else a.res,
           z := if l.setsFlags then none else a.z }

/-- The Z values a reader of Z may see: both when unknown. -/
def zs (a : AState) : List Bool := match a.z with | some b => [b] | none => [false, true]

/-- An access line's width matches the configuration. -/
def narrowOk (cfg : Cfg) (w : Width) : Bool := cfg.sz == .narrow w

/-- A plain access's base, and what it writes: the object through `A`, the slot through `E`. -/
def baseOk (cfg : Cfg) : Reg → Option Wr
  | .x .A => if cfg.obj then some .obj else none
  | .x .E => if cfg.slot then some .slot else none
  | _ => none

/-- **One line's abstract successors**; `none` when the line, or the state, is unsupported. -/
def lineStep (cfg : Cfg) (sh : Shape) (l : Line) (a : AState) : Option (List AState) :=
  let nx := { a.clob l with pc := a.pc + 1 }
  match l with
  | .label _ | .dmb _ | .mov .. | .mvn .. | .neg .. | .alu .. | .cmp .. | .ccmp .. => some [nx]
  | .ldr w _ b => if narrowOk cfg w && (baseOk cfg b).isSome then some [nx] else none
  | .ldar w _ b | .ldapr w _ b =>
    if narrowOk cfg w && b == .x .A && cfg.obj then some [nx] else none
  | .str w _ b =>
    if narrowOk cfg w then (baseOk cfg b).map fun x => [{ nx with log := a.log ++ [x] }]
    else none
  | .stlr w _ b =>
    if narrowOk cfg w && b == .x .A && cfg.obj then some [{ nx with log := a.log ++ [.obj] }]
    else none
  | .amo w _ _ _ _ _ b =>
    if narrowOk cfg w && b == .x .A && cfg.obj then some [{ nx with log := a.log ++ [.obj] }]
    else none
  | .ldx w _ _ b =>
    if narrowOk cfg w && b == .x .A && cfg.obj then some [{ nx with mon := .resv }] else none
  | .ldxp _ _ _ b =>
    if cfg.sz == .wide && b == .x .A && cfg.obj then some [{ nx with mon := .resv }] else none
  | .stx w _ (.x .St) _ b =>
    if narrowOk cfg w && b == .x .A && cfg.obj && a.mon == .resv then
      some [{ nx with log := a.log ++ [.obj], mon := .opened, st := some false },
            { nx with mon := .opened, st := some true }]
    else none
  | .stxp _ (.x .St) _ b =>
    if cfg.sz == .wide && b == .x .A && cfg.obj && a.mon == .resv then
      some [{ nx with log := a.log ++ [.obj], mon := .opened, st := some false },
            { nx with mon := .opened, st := some true }]
    else none
  | .cas w _ _ _ _ b =>
    if narrowOk cfg w && b == .x .A && cfg.obj then some [{ nx with log := a.log ++ [.obj] }, nx]
    else none
  | .casp _ _ _ _ b =>
    if cfg.sz == .wide && b == .x .A && cfg.obj then some [{ nx with log := a.log ++ [.obj] }, nx]
    else none
  | .ldp _ b =>
    if cfg.sz == .wide && ((b == .x .A && cfg.obj) || (b == .x .E && cfg.slot)) then some [nx]
    else none
  | .stp _ b =>
    if cfg.sz == .wide && b == .x .E && cfg.slot then
      some [{ nx with log := a.log ++ [.slotLo, .slotHi] }]
    else none
  | .csel .. => some ((zs a).map fun b => { nx with z := some b })
  | .cset d => some ((zs a).map fun b =>
      { nx with z := some b, res := if d == .x .Res then some b else nx.res })
  | .movFlag d one => some [{ nx with res := if d == .x .Res then some one else nx.res }]
  | .b t => (labelAt sh t).map fun i => [{ a with pc := i }]
  | .bcond c t =>
    match labelAt sh t, c with
    | some i, .EQ =>
      some ((zs a).map fun b => { a with pc := if b then i else a.pc + 1, z := some b })
    | some i, .NE =>
      some ((zs a).map fun b => { a with pc := if b then a.pc + 1 else i, z := some b })
    | _, _ => none
  | .cbnz (.x .St) t =>
    match labelAt sh t, a.st with
    | some i, some b => some [{ a with pc := if b then i else a.pc + 1 }]
    | _, _ => none
  | _ => none

/-- **One abstract step**: a macro at its first line, else the line. -/
def step (cfg : Cfg) (sh : Shape) (a : AState) : Option (List AState) :=
  match macroAt cfg sh a.pc with
  | some m => some (m.post a)
  | none =>
    match sh[a.pc]? with
    | some l => lineStep cfg sh l a
    | none => none

/-- The state is at the end of the shape. -/
def atEnd (sh : Shape) (a : AState) : Bool := a.pc == sh.length

/-- **The certificate**: the entry is in `S`, and every state of `S` not at the end has supported
successors, all in `S`. -/
def Closed (cfg : Cfg) (sh : Shape) (S : List AState) : Bool :=
  S.contains entry && S.all fun a => atEnd sh a ||
    match step cfg sh a with
    | some succs => succs.all S.contains
    | none => false

/-- A bounded worklist; `none` when the fuel runs out or a step is unsupported. -/
def explore (cfg : Cfg) (sh : Shape) : Nat → List AState → List AState → Option (List AState)
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | fuel + 1, a :: work, seen =>
    if seen.contains a then explore cfg sh fuel work seen
    else if atEnd sh a then explore cfg sh fuel work (a :: seen)
    else match step cfg sh a with
      | some succs => explore cfg sh fuel (succs ++ work) (a :: seen)
      | none => none

/-- An analyzed state as an exit. -/
def toExit (a : AState) : AExit := { log := a.log, mon := a.mon, res := a.res, z := a.z }

/-- The explored set, when it is a certificate. -/
def certificate (cfg : Cfg) (sh : Shape) : Option (List AState) :=
  match explore cfg sh 256 [entry] [] with
  | some S => if Closed cfg sh S then some S else none
  | none => none

/-- The analyzed exits. -/
def analyze (cfg : Cfg) (sh : Shape) : Option (List AExit) :=
  (certificate cfg sh).map fun S => (S.filter (atEnd sh)).map toExit

/-- An analyzed exit refines a matrix exit: the same writes and monitor, and the flag and Z
where the matrix states them. -/
def AExit.refines (x y : AExit) : Bool :=
  x.log == y.log && x.mon == y.mon && (y.res.isNone || y.res == x.res) && (y.z.isNone || y.z == x.z)

/-- Every analyzed exit refines a matrix exit (the claim), and every matrix exit is refined by an
analyzed one (abstract coverage: no dead matrix row). -/
def Meets (xs ys : List AExit) : Bool :=
  xs.all (fun x => ys.any (x.refines ·)) && ys.all (fun y => xs.any (·.refines y))

/-- The analyzer meets the matrix on a shape. -/
def check (cfg : Cfg) (sh : Shape) (m : List AExit) : Bool :=
  match analyze cfg sh with
  | some xs => Meets xs m
  | none => false

/-- **The roster check**, one Boolean per key. -/
def rosterOk : Bool := roster.all fun k => check (cfgOf k) (armShape k) (matrix k)

/-- **The 16-byte roster check.** -/
def roster16Ok : Bool := roster16.all fun k => check (cfg16Of k) (armShape16 k) (matrix16 k)

/-! ## The register side conditions -/

/-- A narrow key's role registers, by role, in the order `InlineSpec.roles` lists them. -/
def keyRoles (k : Key) : List Reg :=
  let lse := k.path.lse
  match k.op with
  | .load => [.x .A, .x .Res]
  | .store => [.x .A, .x .V]
  | .exchange => [.x .A, .x .V, .x .Res] ++ (if lse then [] else [.x .St])
  | .fetch op =>
    [.x .A, .x .V] ++
      match lse, LseOp.of? op with
      | true, some l => if l.prep then [.x .Res, .x .Tmp] else [.x .Res]
      | _, _ => [.x .Res, .x .Tmp, .x .St]
  | .casStrong | .casWeak =>
    [.x .A, .x .E, .x .D] ++
      (if lse then [.x .Exp, .x .Obs, .x .Res] else [.x .Exp, .x .Obs, .x .St, .x .Res])
  | .fence => []

/-- A pair role's two registers. -/
def pairRoles (r : Role) : List Reg := [.lo r, .hi r]

/-- A 16-byte key's role registers, by role, in the order `InlineSpec.roles` lists them. -/
def key16Roles (k : Key16) : List Reg :=
  let lse := k.path.lse
  match k.op with
  | .load => [.x .A] ++ pairRoles .Res ++ (if lse then [] else [.x .St])
  | .store =>
    [.x .A] ++ pairRoles .V ++
      (if lse then pairRoles .Obs ++ pairRoles .Cpy else [.hi .Obs, .x .St])
  | .exchange =>
    [.x .A] ++ pairRoles .V ++
      (if lse then pairRoles .Res ++ pairRoles .Cpy else pairRoles .Res ++ [.x .St])
  | .fetch _ =>
    [.x .A] ++ pairRoles .V ++
      (if lse then pairRoles .Res ++ pairRoles .Tmp ++ pairRoles .Cpy
       else pairRoles .Res ++ pairRoles .Tmp ++ [.x .St])
  | .casStrong | .casWeak =>
    [.x .A, .x .E] ++ pairRoles .D ++
      (if lse then pairRoles .Exp ++ pairRoles .Obs ++ [.x .Res]
       else pairRoles .Exp ++ pairRoles .Obs ++ pairRoles .New ++ [.x .St, .x .Res])

/-- **A row's register side conditions**: the shape names only the key's roles, which are
distinct; it reads the object's base and never writes it, and the slot's likewise; a slot comes
with an object. -/
def rowOk (cfg : Cfg) (sh : Shape) (rs : List Reg) : Bool :=
  sh.roles.all (rs.contains ·) && decide rs.Nodup &&
    (!cfg.obj || (sh.roles.contains (.x .A) && !sh.writes.contains (.x .A))) &&
    (!cfg.slot || (cfg.obj && sh.roles.contains (.x .E) && !sh.writes.contains (.x .E)))

/-- Every narrow roster row meets its register side conditions. -/
def rosterRegsOk : Bool := roster.all fun k => rowOk (cfgOf k) (armShape k) (keyRoles k)

/-- Every 16-byte roster row meets its register side conditions. -/
def roster16RegsOk : Bool := roster16.all fun k => rowOk (cfg16Of k) (armShape16 k) (key16Roles k)

/-! ## Suffixes: the branch-conditioned checks

The block-level exits (`check`) do not say which choice led to an exit. These checks explore from
a chosen abstract state, mid-block, and fix the exits reachable from it; `AArch64Asm.Atomic.
Branches` composes them with the branching step's raw paths. -/

/-- **Step closure**: every state of `S` not at the end has supported successors, all in `S`.
`Closed` is this and the entry. -/
def StepClosed (cfg : Cfg) (sh : Shape) (S : List AState) : Bool :=
  S.all fun a => atEnd sh a ||
    match step cfg sh a with
    | some succs => succs.all S.contains
    | none => false

/-- The states explored from `b`, when they are step-closed and contain `b`. -/
def suffixFrom (cfg : Cfg) (sh : Shape) (b : AState) : Option (List AState) :=
  match explore cfg sh 256 [b] [] with
  | some S => if S.contains b && StepClosed cfg sh S then some S else none
  | none => none

/-- **Every end reachable from `b` is the exit `x`, and one is**: the states explored from `b`
include an end state (abstractly, so not a termination claim), and each of their end states'
exit is `x`. -/
def EndsAt (cfg : Cfg) (sh : Shape) (b : AState) (x : AExit) : Bool :=
  match suffixFrom cfg sh b with
  | some S => S.any (atEnd sh) && S.all fun e => !atEnd sh e || toExit e == x
  | none => false

/-- A compare-and-swap line, narrow or 16-byte. -/
def Line.isCas : Line → Bool
  | .cas .. | .casp .. => true
  | _ => false

/-- A narrow store-exclusive line. -/
def Line.isStx : Line → Bool
  | .stx .. => true
  | _ => false

/-- The slot's writes: the narrow slot, or a 16-byte slot's halves. -/
def slotWrs (cfg : Cfg) : List Wr := if cfg.sz == .wide then [.slotLo, .slotHi] else [.slot]

/-- **A compare-exchange head's outcome `b`, at the exit**: on a match (Z set) nothing more is
written; on a mismatch the slot is; the monitor is the entry's, and `Res` is Z. -/
def headExit (cfg : Cfg) (b : AState) : AExit :=
  { log := b.log ++ (if b.z == some true then [] else slotWrs cfg), mon := .entry, res := b.z,
    z := b.z }

/-- The compare-and-swap line of a compare-exchange head that `a` starts. -/
def casAt (cfg : Cfg) (sh : Shape) (a : AState) : Option Nat :=
  match macroAt cfg sh a.pc with
  | some .casHead => some (a.pc + 2)
  | some .caspHead16 => some (a.pc + 3)
  | _ => none

/-- **The `lse` compare-exchange check**: the shape has exactly one compare-and-swap, and a
certificate state's compare-exchange head reaches it; no certificate state sits at it; every
macro is a compare-exchange head, starting with nothing written and the entry's monitor; and
each of its outcomes reaches only its exit (`headExit`). -/
def lseCasOk (cfg : Cfg) (sh : Shape) : Bool :=
  let i := sh.findIdx Line.isCas
  (sh[i]?.map Line.isCas).getD false && (sh.drop (i + 1)).all (fun l => !l.isCas) &&
    match certificate cfg sh with
    | some S => S.any (fun a => casAt cfg sh a == some i) && S.all fun a => a.pc != i &&
        match macroAt cfg sh a.pc with
        | none => true
        | some m => (m == .casHead || m == .caspHead16) && a.log == [] && a.mon == .entry &&
            (m.post a).all fun b => EndsAt cfg sh b (headExit cfg b)
    | none => false

/-- The spurious failure's exit: the slot written, the monitor open, `Res` 0, Z set. -/
def spuriousExit : AExit := { log := [.slot], mon := .opened, res := some false, z := some true }

/-- **The weak baseline check**: the shape has exactly one single-register store-exclusive
(`stxr`/`stlxr`; `Line.isStx` does not count `stxp`/`stlxp`, which the narrow weak block
never uses), and a certificate state sits at it; no state starts a macro; and every
certificate state at it has written nothing, its failure outcome writes nothing more, and that
outcome reaches only the spurious exit. -/
def weakSpuriousOk (cfg : Cfg) (sh : Shape) : Bool :=
  let i := sh.findIdx Line.isStx
  (sh[i]?.map Line.isStx).getD false && (sh.drop (i + 1)).all (fun l => !l.isStx) &&
    match certificate cfg sh with
    | some S => S.any (·.pc == i) && S.all fun a => macroAt cfg sh a.pc == none && (a.pc != i ||
        match step cfg sh a with
        | some [b₁, b₂] => a.log == [] && b₁.log == [.obj] && b₂.log == [] &&
            EndsAt cfg sh b₂ spuriousExit
        | _ => false)
    | none => false

/-- The single-`casp` load's shape. -/
def load16LseShape : Shape → Bool
  | [.casp _ _ .Res .Res (.x .A)] => true
  | _ => false

/-- A narrow key is an `lse` compare-exchange. -/
def _root_.AArch64Asm.Atomic.Key.lseCas (k : Key) : Bool :=
  (k.op == .casStrong || k.op == .casWeak) && k.path.lse

/-- A 16-byte key is an `lse` compare-exchange. -/
def _root_.AArch64Asm.Atomic.Key16.lseCas (k : Key16) : Bool :=
  (k.op == .casStrong || k.op == .casWeak) && k.path.lse

/-- Every narrow `lse` compare-exchange row passes `lseCasOk`. -/
def rosterLseCasOk : Bool := roster.all fun k => !k.lseCas || lseCasOk (cfgOf k) (armShape k)

/-- Every 16-byte `lse` compare-exchange row passes `lseCasOk`. -/
def roster16LseCasOk : Bool :=
  roster16.all fun k => !k.lseCas || lseCasOk (cfg16Of k) (armShape16 k)

/-- Every weak baseline compare-exchange row passes `weakSpuriousOk`. -/
def rosterWeakOk : Bool :=
  roster.all fun k => !(k.op == .casWeak && !k.path.lse) || weakSpuriousOk (cfgOf k) (armShape k)

/-- Every 16-byte `lse` load row is the single `casp`. -/
def roster16LoadOk : Bool :=
  roster16.all fun k => !(k.op == .load && k.path.lse) || load16LseShape (armShape16 k)

end AArch64Asm.Atomic.Mapping
