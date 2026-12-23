/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Asm.Tls
import AArch64Asm.Frame.Function
import AArch64Asm.Interface

/-!
# The AArch64 TLS harness generator (`lake exe a64-tls-gen`)

The AArch64 counterpart of `tests/TlsGen.lean` (milestone 20, step 20.12). Writes, for
`tests/aarch64/tls/run.sh`, the GNU `as` source of four programs, each made of one accessor
function per row of `rows`, every one through the public constructor `Tls.address` and checked
by `AArch64Asm.check` under its target:

* `gen_nonpic.s` (`nonPic`) and `gen_pie.s` (`pie`), linked into executables;
* `gen_ie.s` (`pic` with `iePic`), every access initial-exec, linked as a shared library loaded at
  startup and directly into a PIE;
* `gen_dyn.s` (`pic`), every access a TLS descriptor, linked as a shared library loaded at
  startup, `dlopen`ed (its 1 MiB `.tbss` puts it in dynamic TLS) and directly into executables.

The thread-local symbols: `lx_own` (global, default visibility, `.tdata`, initial value 0x1111),
`lx_own_loc` (local, 0x2222), `lx_own_hid` (hidden, 0x3333) and `lx_big` (global, 1 MiB of
`.tbss`, zero), defined here; `lx_counter`, defined by the C driver (5), and `lx_libtls`, by the
C library `libtls.so` (7), imported. Each symbol has two accessors, `<sym>_a` and `<sym>_b`, with
the destination and scratch registers of `regPairs` (the row's index into it), so that both
`x0` and other registers, callee-saved ones included, receive the address.

Each accessor's body is exactly the access's code (`Tls.Access.items`), in a `Frame.function`:
a leaf one for the static models, whose code writes no `x30`, and one with a frame record for
the descriptor, which is a call. The address is left in the access's own `dst`: the driver
calls the accessors through a trampoline that loads every register first and reads them all
after, so that the declared clobbers (`Tls.Access.clobbers`, written to the inventory) are
checked against what the code writes.

`acc.txt` is the inventory, one line per accessor: `PROG FN SYM MODEL DST TMP XREGS NZCV`, the
model, destination and declared clobbers read from the `Tls.Access` that was emitted (`XREGS`
the declared general registers' numbers, comma separated; `NZCV` 1 or 0). `notes.txt` has, per
local-exec accessor, `PROG FN SYM BOUND RANGE`: the lower bound of `TPREL` that `AArch64Asm.notes`
(the CLI's note) gives at its `:tprel_hi12:` (`-` for none), and whether the note flags it out
of range (`range`: "out of range if linked as written"; `in`: no flag; `-` with no bound), for
the script to compare with the bound it computes and with the linked value.

**The addend cases** (`addendRows`, written only with the argument `addends`): local-exec accesses
to `lx_big` plus an addend, through `Emit.localExecSeq` (the public emitter; `Tls.address` emits
none), in `gen_nonpic.s` and `gen_pie.s`. `run.sh` passes `addends` by default
(`LXA_TLS_ADDENDS=0` leaves them out).

Usage: `a64-tls-gen OUTDIR [addends]`. Exits 1 when a program is refused or `Tls.address`
misbehaves (the files are still written).
-/

open VerifiedAsm AArch64Asm AArch64Asm.Frame Kraken.AArch64

namespace A64TlsGen

/-- A thread-local symbol of the harness: name, binding, visibility, section (`.tdata` with an
initial value, or `.tbss` with a size), defined here. -/
structure Own where
  name : String
  binding : Binding
  vis : Visibility
  tdata : Bool
  /-- The initial value (`.tdata`), or the size in bytes (`.tbss`). -/
  val : Nat

def owns : List Own :=
  [⟨"lx_own", .global, .default, true, 0x1111⟩, ⟨"lx_own_loc", .«local», .default, true, 0x2222⟩,
   ⟨"lx_own_hid", .global, .hidden, true, 0x3333⟩, ⟨"lx_big", .global, .default, false, 1 <<< 20⟩]

def externs : List String := ["lx_counter", "lx_libtls"]

def tlsSymbols : List Symbol :=
  owns.map (fun o =>
    { name := o.name, binding := o.binding, visibility := o.vis, type := .tlsObject,
      definition := some (.atLabel (.bytes (if o.tdata then 8 else o.val))) }) ++
  externs.map fun n => { name := n, type := .tlsObject }

/-- An undefined weak thread-local symbol, which `Tls.address` must refuse. -/
def weakSym : Symbol := { name := "lx_weak", binding := .weak, type := .tlsObject }

/-- The destination and scratch registers, by row: `x0` and the descriptor's fixed registers,
the intra-procedure-call registers, and both orders of a pair. Only the caller-saved `x0`-`x17`:
a `Frame.function` body must keep the callee-saved ones (and `x18`, the platform register,
`x29` and `x30`, the frame record and the link register a leaf's `ret` uses). -/
def regPairs : List (XReg × XReg) :=
  [(.X0, .X1), (.X9, .X10), (.X17, .X16), (.X1, .X0), (.X14, .X15), (.X5, .X11),
   (.X13, .X3), (.X12, .X0), (.X2, .X7), (.X16, .X17), (.X6, .X2), (.X8, .X4)]

/-- The accessors of a program: `(function, symbol)`, `<sym>_a` and `<sym>_b` for every symbol. -/
def rows : List (String × String) :=
  ((owns.map (·.name)) ++ externs).flatMap fun s => [(s!"{s}_a", s), (s!"{s}_b", s)]

/-- The addend cases: `(function, addend)`, local-exec to `lx_big + addend`. -/
def addendRows : List (String × Int64) :=
  [("lx_big_p8", 8), ("lx_big_p4096", 4096), ("lx_big_pfff8", 0xfff8), ("lx_big_pfffff8", 0xffff8)]

/-- The programs: name, code model, `iePic`. -/
def progs : List (String × CodeModel × Bool) :=
  [("nonpic", .nonPic, false), ("pie", .pie, false), ("ie", .pic, true), ("dyn", .pic, false)]

def allXRegs : List XReg :=
  [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12, .X13, .X14, .X15, .X16,
   .X17, .X18, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29, .X30]

def regNum (r : XReg) : Nat := allXRegs.idxOf r

def fnSym (n : String) : Symbol :=
  { name := n, type := .function, definition := some (.atLabel (.untilLabel s!".Lend_{n}")) }

def modelName : TlsModel → String
  | .localExec => "LE" | .initialExec => "IE" | .generalDynamic => "GD" | .localDynamic => "LD"

/-- The function `name` around the fragment `f` (its code and call markers): a leaf, or with a
frame record when the code is a call. -/
def fnItems (name : String) (call : Bool) (f : VerifiedAsm.Fragment aarch64 Clobbers) :
    Except String (List Item) := do
  let cfg : FrameConfig := if call then {} else { leaf := true }
  let items ← Frame.function cfg name [.code f]
  return items ++ [Item.label s!".Lend_{name}"]

/-- An accessor: function name, symbol, the access emitted (`model`, `result`, `clobbers`; the
code is in `items`), its scratch register, and its items. -/
structure Fn where
  name : String
  sym : String
  model : TlsModel
  dst : XReg
  tmp : XReg
  clobbers : Clobbers
  items : List Item
  /-- A local-exec accessor's `add Xd, Xd, :tprel_hi12:sym, lsl #12`, the item its note must
  name. -/
  hi : Option Item := none

/-- The accessors of a program, through `Tls.address` (and `Emit.localExecSeq` for the addend
cases). -/
def functions (cm : CodeModel) (ie addends : Bool) : Except String (List Fn) := do
  let mut out : Array Fn := #[]
  for ((fname, s), i) in rows.zipIdx do
    let (dst, tmp) := regPairs.getD (i % regPairs.length) (.X0, .X1)
    let a ← Tls.address cm tlsSymbols s dst tmp ie
    if a.result != dst then throw s!"{fname}: the address is in another register than dst"
    out := out.push { name := fname, sym := s, model := a.model, dst := a.result, tmp,
                      clobbers := a.clobbers, items := ← fnItems fname a.isCall a.fragment,
                      hi := if a.model == .localExec then (a.seq.prog[1]?).map .kraken else none }
  if addends && cm != .pic then
    for ((fname, k), i) in addendRows.zipIdx do
      let (dst, tmp) := regPairs.getD (i % regPairs.length) (.X0, .X1)
      let code := Emit.localExecSeq "lx_big" dst k
      out := out.push { name := fname, sym := s!"lx_big+{k.toInt}", model := .localExec, dst,
                        tmp, clobbers := Tls.clobbersOf .localExec dst tmp,
                        items := ← fnItems fname false { prog := code },
                        hi := (code[1]?).map .kraken }
  return out.toList

def tdataItems : List Item :=
  owns.filter (·.tdata) |>.flatMap fun o =>
    [Item.align 3 .explicit, Item.label o.name] ++ (Item.int? 8 o.val).toList

def tbssItems : List Item :=
  owns.filter (!·.tdata) |>.flatMap fun o => [Item.align 4 .explicit, Item.label o.name, Item.zero o.val]

def program (fs : List Fn) : AArch64Asm.Program :=
  { sections := [{ name := .text, items := fs.flatMap (·.items) },
                 { name := .tdata, items := tdataItems }, { name := .tbss, items := tbssItems }],
    symbols := tlsSymbols ++ fs.map (fnSym ·.name) }

/-- The inventory's clobbers: every field of `Clobbers`, in its order, the registers sorted and
without duplicates, each flag `0` or `1` (`0,1,30 0 1 1 1`: `xregs sp nzcv excl unknown`). The
anonymous-constructor pattern names every field, so a field added to `Clobbers` stops this from
elaborating until it is rendered too. -/
def clobberText : Clobbers → String
  | ⟨xregs, sp, nzcv, excl, unknown⟩ =>
    let xs := (xregs.map regNum).eraseDups.mergeSort (· ≤ ·)
    let b (x : Bool) : String := if x then "1" else "0"
    s!"{",".intercalate (xs.map toString)} {b sp} {b nzcv} {b excl} {b unknown}"

-- Each field changes the rendering on its own.
#guard [{ xregs := [.X3] }, { sp := true }, { nzcv := true }, { excl := true }, { unknown := true }].all
  fun (c : Clobbers) => clobberText c != clobberText {}
#guard clobberText Link.LinkModel.tlsDescClobbers = "0,1,30 0 1 1 1"

/-- The note's target for the accessor's symbol: the name quoted, then the addend (`"lx_big"+8`). -/
def noteTarget (sym : String) : String :=
  match sym.splitOn "+" with
  | [b, k] => s!"{repr b}+{k}"
  | _ => s!"{repr sym}"

/-- The note's bound at each local-exec accessor. Each note line names one item
(`sections[0].items[K]: TARGET: …`), which must be exactly a local-exec accessor's
`:tprel_hi12:` `add` (`Fn.hi`, found here in `.text`'s items) with the accessor's own target;
every local-exec accessor must have exactly one line. A bound is either bare (`at least B`) or
flagged (`at least B, out of range if linked as written`); anything else after it is a mismatch.
Returns `(function, symbol, bound, range flag)`, or the mismatches. -/
def noteBounds (fs : List Fn) (note : List String) :
    Except (List String) (List (String × String × String × String)) := Id.run do
  -- The global index of each local-exec accessor's `:tprel_hi12:` item.
  let mut his : Array (Nat × Fn) := #[]
  let mut k := 0
  let mut errs : Array String := #[]
  for f in fs do
    if let some h := f.hi then
      let same : Item → Bool := fun it => match it, h with
        | .kraken d, .kraken e => d == e
        | _, _ => false
      match f.items.findIdx? same with
      | some i => his := his.push (k + i, f)
      | none => errs := errs.push s!"{f.name}: its :tprel_hi12: add is not among its items"
    k := k + f.items.length
  let mut out := #[]
  let mut seen : Array String := #[]
  for line in note.drop 1 do
    let some rest := (line.splitOn "sections[0].items[").tail.head? |
      errs := errs.push s!"a note line without an item: {line}"; continue
    let some idx := ((rest.splitOn "]").headD "").toNat? |
      errs := errs.push s!"a note line without an item index: {line}"; continue
    let tail := String.intercalate "]" ((rest.splitOn "]").drop 1)
    let target := ((tail.drop 2).toString.splitOn ": ").headD ""
    let (bound, flag) := match (rest.splitOn "at least ").tail.head? with
      | some b =>
        let parts := b.splitOn ","
        let flag := match parts.drop 1 with
          | [] => "in"
          | [w] => if w.trimAscii.toString == "out of range if linked as written" then "range" else "?"
          | _ => "?"
        ((parts.headD b).trimAscii.toString, flag)
      | none => ("-", "-")
    if flag == "?" then
      errs := errs.push s!"a note bound followed by something other than the range flag: {line}"; continue
    match his.find? (·.1 == idx) with
    | none => errs := errs.push s!"a note names item {idx}, which is no local-exec accessor's :tprel_hi12: add: {line}"
    | some (_, f) =>
      if target != noteTarget f.sym then
        errs := errs.push s!"{f.name}: the note names {target}, not {noteTarget f.sym}: {line}"
      else if seen.contains f.name then errs := errs.push s!"{f.name}: a second note line: {line}"
      else
        seen := seen.push f.name
        out := out.push (f.name, f.sym, bound, flag)
  for (_, f) in his do
    unless seen.contains f.name do errs := errs.push s!"{f.name}: no note line"
  return if errs.isEmpty then .ok out.toList else .error errs.toList

def main (args : List String) : IO UInt32 := do
  let (out, addends) ← match args with
    | [o] => pure (o, false)
    | [o, "addends"] => pure (o, true)
    | _ => IO.eprintln "usage: a64-tls-gen OUTDIR [addends]"; return 2
  IO.FS.createDirAll out
  let mut bad := false
  let mut inv := ""
  let mut notes := ""
  for (pname, cm, ie) in progs do
    let fs ← match functions cm ie addends with
      | .ok fs => pure fs
      | .error e => IO.eprintln s!"a64-tls-gen ({pname}): {e}"; return 1
    let p := program fs
    match AArch64Asm.check { codeModel := cm, iePic := ie } p with
    | .ok c => IO.FS.writeFile s!"{out}/gen_{pname}.s" (AArch64Asm.print c)
    | .error es =>
      IO.eprintln s!"a64-tls-gen ({pname}): the checker refuses the program: {es.toList.take 5 |>.map toString}"
      bad := true
      IO.FS.writeFile s!"{out}/gen_{pname}.s" p.print
    for f in fs do
      inv := inv ++ s!"{pname} {f.name} {f.sym} {modelName f.model} {regNum f.dst} {regNum f.tmp} {clobberText f.clobbers}\n"
    match noteBounds fs (AArch64Asm.notes p) with
    | .ok bs => for (fn, sym, b, r) in bs do notes := notes ++ s!"{pname} {fn} {sym} {b} {r}\n"
    | .error es =>
      for e in es do IO.eprintln s!"a64-tls-gen ({pname}): the note: {e}"
      bad := true
    -- An undefined weak symbol is refused, with and without `iePic`.
    for ie' in [false, true] do
      if let .ok _ := Tls.address cm (tlsSymbols ++ [weakSym]) "lx_weak" .X0 .X1 ie' then
        IO.eprintln s!"a64-tls-gen ({pname}, iePic {ie'}): Tls.address accepted the undefined weak lx_weak"
        bad := true
  IO.FS.writeFile s!"{out}/acc.txt" inv
  IO.FS.writeFile s!"{out}/notes.txt" notes
  return if bad then 1 else 0

end A64TlsGen

def main (args : List String) : IO UInt32 := A64TlsGen.main args
