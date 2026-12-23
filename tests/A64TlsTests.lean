/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Tls
import AArch64Asm.Frame.Function
import A64LinkTests

/-!
# Unit tests of `Tls.address` and the TLS emitters on AArch64

`#guard`s, run at build time (`lake build A64TlsTests`), on `AArch64Asm.Tls` and the TLS
emitters of `AArch64Asm.Program.CodeModel` (milestone 20, step 20.10): the emitted text; the
model `Tls.address` picks for every kind of thread-local name under every code model, with and
without the opt-in `iePic`; its refusals; that every accepted access, into every register, passes
`check` exactly under the targets its model claims and is refused under the others; that the
checker reads it as the sequence of its model, symbol and addend; and that its declared clobbers
are the registers its instructions write. Every access is made through the public constructor
`Tls.address`, on the symbol table of the program it is checked in (`A64LinkTests.tlsSyms`).
-/

open VerifiedAsm AArch64Asm AArch64Asm.AArch64 Kraken.AArch64 A64ProgramTests A64LinkTests

namespace A64TlsTests

/-! ## The sequences -/

-- The three sequences, as `as` reads them.
#guard text (Emit.localExecSeq "tv" .X3) ==
  ["mrs x3, tpidr_el0", "add x3, x3, :tprel_hi12:tv, lsl #12", "add x3, x3, :tprel_lo12_nc:tv"]
#guard text (Emit.initialExecSeq "te" .X3 .X9) ==
  ["adrp x3, :gottprel:te", "ldr x3, [x3, :gottprel_lo12:te]", "mrs x9, tpidr_el0",
   "add x3, x3, x9"]
#guard text (Emit.descriptorSeq "te" .X7).prog ==
  ["adrp x0, :tlsdesc:te", "ldr x1, [x0, :tlsdesc_lo12:te]", "add x0, x0, :tlsdesc_lo12:te",
   "blr x1", "mrs x1, tpidr_el0", "add x7, x0, x1"]
/-- Items as `as` reads them. -/
def itemText (its : List AArch64Asm.Item) : List String :=
  its.flatMap (VerifiedAsm.Print.item .text ·)

-- The descriptor's items carry the `.tlsdesccall` marker just before the `blr`.
#guard itemText (Emit.tlsAddrSeq .generalDynamic "te" .X7 .X9).items ==
  ["\tadrp x0, :tlsdesc:te", "\tldr x1, [x0, :tlsdesc_lo12:te]",
   "\tadd x0, x0, :tlsdesc_lo12:te", "\t.tlsdesccall te", "\tblr x1", "\tmrs x1, tpidr_el0",
   "\tadd x7, x0, x1"]
-- The static models' items are their code's, with no marker.
#guard itemText (Emit.tlsAddrSeq .localExec "tv" .X3 .X9).items ==
    (text (Emit.localExecSeq "tv" .X3)).map ("\t" ++ ·) &&
  itemText (Emit.tlsAddrSeq .initialExec "te" .X3 .X9).items ==
    (text (Emit.initialExecSeq "te" .X3 .X9)).map ("\t" ++ ·)
-- `tlsAddrSeq` by model; `localDynamic`, which `tlsModel` never picks, is the descriptor.
#guard text (Emit.tlsAddrSeq .localExec "tv" .X3 .X9).prog == text (Emit.localExecSeq "tv" .X3) &&
  text (Emit.tlsAddrSeq .initialExec "tv" .X3 .X9).prog ==
    text (Emit.initialExecSeq "tv" .X3 .X9) &&
  [TlsModel.generalDynamic, .localDynamic].all fun m =>
    itemText (Emit.tlsAddrSeq m "tv" .X3 .X9).items == itemText (Emit.descriptorSeq "tv" .X3).items

/-- Whether `.tlsdesccall sym` is the only marker of `its`, and is immediately followed by
`blr x1`. -/
def markedBlr (sym : Kraken.Label) (its : List AArch64Asm.Item) : Bool :=
  (its.filter (· matches .tlsdescCall _)).length == 1 &&
    (its.zip its.tail).any fun (a, b) =>
      (match a with | .tlsdescCall s => s == sym | _ => false) &&
        VerifiedAsm.Print.item .text b == ["\tblr x1"]

-- The TLS access APIs return the code with its marker: the descriptor's items, and those of
-- `CodeModel.tlsAddr` under `pic` (without `iePic`, preemptible or not), have `.tlsdesccall`
-- immediately before the `blr x1`; the static models have no marker. (`Emit.items` takes bare
-- `Code`, so `Emit.items (Emit.tlsAddrSeq ..)`, which would drop the marker, does not typecheck.)
#guard [TlsModel.generalDynamic, .localDynamic].all fun m =>
  markedBlr "tv" (Emit.tlsAddrSeq m "tv" .X3 .X9).items
#guard [false, true].all fun pre =>
  markedBlr "tv" (CodeModel.tlsAddr .pic pre "tv" .X3 .X9).items &&
  ((CodeModel.tlsAddr .pic pre "tv" .X3 .X9 (iePic := true)).items.all
    (!· matches .tlsdescCall _)) &&
  [CodeModel.nonPic, .pie].all fun cm =>
    (CodeModel.tlsAddr cm pre "tv" .X3 .X9).items.all (!· matches .tlsdescCall _)
-- And so does a fragment of it, whatever its clobbers.
#guard markedBlr "tv" ((CodeModel.tlsAddr .pic false "tv" .X3 .X9).toFragment
  ({} : Clobbers)).items

/-! ## The model -/

/-- The symbol table `tprog`'s programs carry. -/
def allSyms : List Symbol := A64LinkTests.syms ++ tlsSyms

/-- The six targets: each code model, without and with `iePic`. -/
def targets : List (CodeModel × Bool) :=
  [(.nonPic, false), (.pie, false), (.pic, false), (.nonPic, true), (.pie, true), (.pic, true)]
def target : CodeModel × Bool → Target
  | (cm, false) => tgt cm
  | (cm, true) => tgtIe cm

/-- The model each name gets, under the six targets (in `targets`' order), written out from
`tlsSyms`' table: a definition here or a hidden name (`thx`) is not preemptible in an executable,
an undefined default one (`te`) is; under `pic` every name goes through its descriptor, or
initial-exec with `iePic`. The undefined weak `tw` is rejected (`none`). -/
def expectedModels : List (String × List (Option TlsModel)) :=
  let le := some TlsModel.localExec
  let ie := some TlsModel.initialExec
  let gd := some TlsModel.generalDynamic
  [("tv", [le, le, gd, le, le, ie]), ("tl", [le, le, gd, le, le, ie]),
   ("th", [le, le, gd, le, le, ie]), ("twd", [le, le, gd, le, le, ie]),
   ("te", [ie, ie, gd, ie, ie, ie]), ("thx", [le, le, gd, le, le, ie]),
   ("tw", [none, none, none, none, none, none])]
#guard expectedModels.length == tlsSyms.length &&
  expectedModels.map (·.1) == tlsSyms.map (·.name) && expectedModels.all (·.2.length == 6)

/-- `Tls.address`'s access for `sym` under `t`, into `dst` with scratch `tmp`. -/
def addr (t : CodeModel × Bool) (sym : String) (dst tmp : XReg) : Except String Tls.Access :=
  Tls.address t.1 allSyms sym dst tmp t.2

def modelOf (t : CodeModel × Bool) (sym : String) : Option TlsModel :=
  match addr t sym .X0 .X1 with
  | .ok a => some a.model
  | .error _ => none

#guard expectedModels.all fun (s, ms) => targets.map (modelOf · s) == ms

-- The undefined weak name, and a scratch register equal to the destination, are refused, under
-- every target, with their own messages.
def errOf : Except String Tls.Access → Option String
  | .error e => some e
  | .ok _ => none
#guard targets.all fun t =>
  errOf (addr t "tw" .X0 .X1) == some "Tls.address: tw is an undefined weak thread-local symbol, which may be absent; no TLS sequence yields a null address for it" &&
  errOf (addr t "tv" .X4 .X4) == some "Tls.address: the scratch register must differ from the destination (both x4)"

/-! ## Every access passes `check` under exactly the targets its model claims -/

/-- The targets (in `targets`' order) a model's sequence is accepted under, written out from the
rules (`Check.tlsError?`): local-exec in executables, with or without `iePic`; initial-exec in
executables and under `pic` with `iePic`; the descriptor under `pic` only. -/
def claims : TlsModel → List Bool
  | .localExec => [true, true, false, true, true, false]
  | .initialExec => [true, true, false, true, true, true]
  | .generalDynamic | .localDynamic => [false, false, true, false, false, true]

/-- Whether `check` accepts the program with the access's items in `.text`, under each target. -/
def verdictsOf (c : List AArch64Asm.Item) : List Bool :=
  targets.map fun t => ok (target t) (tprog c)

/-- The access's items (`Tls.Access.items`: its code, and the descriptor's call marker), when
`Tls.address` accepts. -/
def codeOf (t : CodeModel × Bool) (sym : String) (dst tmp : XReg) :
    Option (TlsModel × List AArch64Asm.Item) :=
  match addr t sym dst tmp with
  | .ok a => some (a.model, a.items)
  | .error _ => none

-- Every name, under every target it is emitted for: accepted exactly under its model's claims,
-- which include the target it was emitted for.
#guard (tlsSyms.map (·.name)).all fun s => targets.all fun t =>
  match codeOf t s .X0 .X1 with
  | some (m, c) => verdictsOf c == claims m && (claims m)[targets.idxOf t]! == true
  | none => s == "tw"
-- The claims are not vacuous: each model is refused somewhere, and accepted somewhere.
#guard [TlsModel.localExec, .initialExec, .generalDynamic].all fun m =>
  (claims m).any id && (claims m).any (!·)

/-- Every register but `r`, and a register different from `r`. -/
def others (r : XReg) : List XReg := xregs.filter (· != r)
def other (r : XReg) : XReg := if r == .X5 then .X6 else .X5

-- Into every register, with every scratch register: each model's access (emitted for `nonPic`
-- for local-exec to `tv`, `pie` for initial-exec to `te`, `pic` for the descriptor, `pic` with
-- `iePic` for initial-exec there) passes `check` under exactly its model's claims.
def regCases : List ((CodeModel × Bool) × String × TlsModel) :=
  [((.nonPic, false), "tv", .localExec), ((.pie, false), "te", .initialExec),
   ((.pic, false), "tv", .generalDynamic), ((.pic, true), "tv", .initialExec)]
#guard regCases.all fun (t, s, m) =>
  xregs.all (fun d => match codeOf t s d (other d) with
    | some (m', c) => m' == m && verdictsOf c == claims m
    | none => false) &&
  xregs.all (fun tmp => match codeOf t s (other tmp) tmp with
    | some (m', c) => m' == m && verdictsOf c == claims m
    | none => false)
-- The register pairs that ran: 31 destinations and 31 scratch registers per case.
#guard xregs.length == 31 && (xregs.map other).all (fun r => xregs.contains r) &&
  xregs.all (fun r => other r != r)

-- Why `Tls.address` refuses `tmp = dst`: the initial-exec sequence would then load the GOT slot
-- into the register the `mrs` overwrites, and the checker refuses it (a clean twin, `tmp`
-- different, is accepted on the same name and target).
#guard xregs.all fun r =>
  !ok (tgt .nonPic) (tprog (Emit.items (Emit.initialExecSeq "te" r r))) &&
  ok (tgt .nonPic) (tprog (Emit.items (Emit.initialExecSeq "te" r (other r))))
-- The other two do not use `tmp`.
#guard xregs.all fun r =>
  ok (tgt .nonPic) (tprog (Emit.tlsAddrSeq .localExec "tv" r r).items) &&
  ok (tgt .pic) (tprog (Emit.tlsAddrSeq .generalDynamic "tv" r r).items)

-- Two accesses in a row, each to its own name, are two sequences, and pass `check`.
#guard match codeOf (.nonPic, false) "tv" .X2 .X3, codeOf (.nonPic, false) "te" .X4 .X2 with
  | some (_, c₁), some (_, c₂) =>
    ok (tgt .nonPic) (tprog (c₁ ++ c₂)) &&
    (seqsOf (tprog (c₁ ++ c₂))).map (fun q => (q.model, q.sym, q.items)) ==
      [(.localExec, "tv", [3, 4, 5]), (.initialExec, "te", [6, 7, 8, 9])]
  | _, _ => false

-- Local-exec is reported by the note (exit 0), initial-exec and the descriptor are not.
#guard match codeOf (.nonPic, false) "tv" .X0 .X1, codeOf (.nonPic, false) "te" .X0 .X1,
    codeOf (.pic, false) "tv" .X0 .X1 with
  | some (_, le), some (_, ie), some (_, gd) =>
    (notes (tprog le)).length == 2 && notes (tprog ie) == [] && notes (tprog gd) == []
  | _, _, _ => false

-- A local-exec addend: the emitter's sequence carries it (one sequence, addend 8). Whether the
-- checker accepts it depends on the pinned printer (Kraken's `a64-tls-addend`, step 20.3b), and
-- is `A64LinkTests`' to check.
#guard (seqsOf (tprog (Emit.items (Emit.localExecSeq "tv" .X0 8)))).map
    (fun q => (q.model, q.sym, q.addend, q.items)) == [(.localExec, "tv", 8, [3, 4, 5])]

/-! ## The checker reads each access as its sequence -/

-- One sequence, of the access's model, symbol and addend 0, over exactly its items (after the
-- function's 3), for every accepted name and target (`Tls.access_tlsSeqAt` proves this).
#guard (tlsSyms.map (·.name)).all fun s => targets.all fun t =>
  match codeOf t s .X0 .X1 with
  | some (m, c) =>
    (seqsOf (tprog c)).map (fun q => (q.model, q.sym, q.addend, q.items)) ==
      [(AArch64.tlsSeqModel m, s, 0, List.range' 3 c.length)]
  | none => true

/-! ## The declared clobbers are what the code writes -/

/-- The general-purpose registers the instructions of `c` write (`Frame.Writes.ofInstr`; the
descriptor call's `blr` writes `x30`, and its `adrp`/`add` write `x0`), deduplicated. -/
def written (c : Code) : List XReg :=
  (c.flatMap fun
    | .instr i => (Frame.Writes.ofInstr i).xregs
    | _ => []).eraseDups

/-- Whether two register lists hold the same registers. -/
def sameRegs (a b : List XReg) : Bool := a.all b.contains && b.all a.contains

-- Every access, into every register and with every scratch register: its clobbers name exactly
-- the registers its code writes, no `sp`, and the flags only for the descriptor call (whose
-- resolver may change them; no instruction of the static sequences sets them, as the text
-- above shows).
#guard regCases.all fun (t, s, _) =>
  (xregs.flatMap fun d => [(d, other d), (other d, d)]).all fun (d, tmp) =>
    match addr t s d tmp with
    | .ok a => sameRegs a.clobbers.xregs (written a.seq.prog) && !a.clobbers.sp &&
      a.clobbers.nzcv == a.isCall && (Frame.Writes.ofInstr <$> (a.seq.prog.filterMap fun
        | .instr i => some i
        | _ => none)).all (!·.sp) && a.result == d
    | .error _ => false
-- What each model writes, pinned: `dst`; `dst` and `tmp`; `x0`, `x1`, `x30` and `dst`.
#guard match addr (.nonPic, false) "tv" .X3 .X9, addr (.nonPic, false) "te" .X3 .X9,
    addr (.pic, false) "tv" .X3 .X9 with
  | .ok le, .ok ie, .ok gd =>
    written le.seq.prog == [.X3] && written ie.seq.prog == [.X3, .X9] &&
    written gd.seq.prog == [.X0, .X1, .X30, .X3] && !le.isCall && !ie.isCall && gd.isCall
  | _, _, _ => false

-- The descriptor's clobbers are the resolver's shared summary (`Link.LinkModel.tlsDescClobbers`,
-- what `TlsDescRet` lets the call change) and `dst`, for every destination and under both
-- dynamic models: so whatever the summary declares, the access declares. The static models'
-- clobbers are exactly the registers their instructions write, and nothing else (no `sp`, no
-- flags, and no other field of `Clobbers`, which a structural equality would catch).
open Link.LinkModel (tlsDescClobbers) in
#guard xregs.all fun d =>
  Tls.clobbersOf .generalDynamic d (other d) == tlsDescClobbers ∪ { xregs := [d] } &&
  Tls.clobbersOf .localDynamic d (other d) == tlsDescClobbers ∪ { xregs := [d] } &&
  (match addr (.pic, false) "tv" d (other d) with
    | .ok a => a.clobbers == tlsDescClobbers ∪ { xregs := [d] } &&
      tlsDescClobbers.xregs.all a.clobbers.xregs.contains &&
      (!tlsDescClobbers.sp || a.clobbers.sp) && (!tlsDescClobbers.nzcv || a.clobbers.nzcv)
    | .error _ => false)
#guard [((CodeModel.nonPic, false), "tv"), ((.pie, false), "te"), ((.pic, true), "tv")].all
  fun (t, s) => (xregs.flatMap fun d => [(d, other d), (other d, d)]).all fun (d, tmp) =>
    match addr t s d tmp with
    | .ok a => !a.isCall && a.clobbers == { xregs := written a.seq.prog }
    | .error _ => false

end A64TlsTests
