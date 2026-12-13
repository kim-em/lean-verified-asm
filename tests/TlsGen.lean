/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import LeanX86Asm.Tls
import LeanX86Asm.Program.Check
import LeanX86Asm.Link.Relocs
import ElfOut
import LeanX86Asm.Block.Code
import LeanX86Asm.Interface

/-!
# The TLS harness generator

Writes `gen_nonpic.s`, `gen_pie.s` and `gen_pic.s`: for each thread-local symbol, the
functions `<sym>_addr` (its address, by `Tls.address`) and `<sym>_inc` (increment it, return the
new value), and `<sym>_ie_*` under `pic` with initial-exec opted in (`iePic`); and
`gen_dyn.s`, `gen_pic.s` without the initial-exec accessors (general- and local-dynamic only,
for a library that can be `dlopen`ed). The symbols:

* `lx_counter`, defined by the C executable (`main.c`), and `lx_libtls`, by a C shared library
  (`libtls.c`): undefined here, so initial-exec in an executable and general-dynamic in a
  library;
* `lx_own` (global, default visibility, initial value 0x1111) and `lx_own_loc` (local, 0x2222)
  defined here, and under `pic` also `lx_own_hid` (hidden, 0x3333): local-exec in an executable,
  general-dynamic (`lx_own`, preemptible) and local-dynamic under `pic`.

Every program passes `Program.check` and `Program.checkLink`; `models.txt` lists, for each
accessor and code model (`dyn` for `gen_dyn.s`), the model of the access that was actually
emitted (the `Tls.Access` whose items are the accessor's code). `tests/tls/run.sh` checks it
against the expected models, and checks each accessor's relocations in the assembled object
against the model listed for it. `Tls.address` must reject an undefined weak thread-local symbol (`lx_weak`) under
every code model, with and without `iePic`. Usage: `tls-gen OUTDIR`.
-/

open LeanX86Asm Kraken.X64

namespace TlsGen

def ins (op : Operation .W64) : Item x86_64 := .instr (.regular .W64 .W64 op false)
def ret : Item x86_64 := ins .ret
def movq (dst src : Reg64) : Item x86_64 :=
  ins (.mov (.reg (.low dst .W64)) (.regOrMem (.reg (.low src .W64))))
def rsp (k : Int64) (add : Bool) : Item x86_64 :=
  if add then ins (.add (.reg (.low .rsp .W64)) (.imm (.int64 k)))
  else ins (.sub (.reg (.low .rsp .W64)) (.imm (.int64 k)))
def at0 (r : Reg64) : AddrExpr := (⟨r, 0⟩ : Block.Addr).at 0

def fnSym (n : String) : Symbol :=
  { name := n, type := .function, definition := some (.atLabel (.untilLabel s!".Lend_{n}")) }

def fn (n : String) (body : List (Item x86_64)) : List (Item x86_64) :=
  [Item.align 4, Item.label n] ++ body ++ [Item.label s!".Lend_{n}"]

/-- The own thread-local symbols: name, binding, visibility, initial value. -/
def owns (cm : CodeModel) : List (String × Binding × Visibility × Nat) :=
  [("lx_own", .global, .default, 0x1111), ("lx_own_loc", .«local», .default, 0x2222)] ++
  (if cm == .pic then [("lx_own_hid", .global, .hidden, 0x3333)] else [])

def externs : List String := ["lx_counter", "lx_libtls"]

def tlsSymbols (cm : CodeModel) : List Symbol :=
  (owns cm).map (fun (n, b, v, _) =>
    { name := n, binding := b, visibility := v, type := .tlsObject,
      definition := some (.atLabel (.bytes 8) 3) }) ++
  externs.map fun n => { name := n, type := .tlsObject }

/-- The accessors of `sym`: `(function name suffix, iePic)`; `ie` for the initial-exec ones. -/
def variants (cm : CodeModel) (ie : Bool) (sym : String) : List (String × Bool) :=
  [("", false)] ++
  (if ie && cm == .pic && (sym == "lx_counter" || sym == "lx_own_hid") then [("_ie", true)]
   else [])

def accessors (cm : CodeModel) (ie : Bool := true) : List (String × String × Bool) :=
  ((owns cm).map (·.1) ++ externs).flatMap fun s =>
    (variants cm ie s).map fun (sfx, ie) => (s, sfx, ie)

def throwE {α : Type} [Inhabited α] (what : String) (e : Except String α) : α :=
  match e with
  | .ok a => a
  | .error msg => panic! s!"{what}: {msg}"

instance : Inhabited Tls.Access := ⟨Tls.access .nonPic [] "" .rax⟩

/-- The address of `sym` in `%rax` (`dst` `%rdx` for the static models), then `tail` on it; and
the access emitted. -/
def body (cm : CodeModel) (sym : String) (ie : Bool) (tail : List (Item x86_64)) :
    List (Item x86_64) × Tls.Access :=
  let a := throwE "Tls.address" (Tls.address cm (tlsSymbols cm) sym .rdx ie)
  let core := a.items ++ (if a.result == .rax then [] else [movq .rax a.result]) ++ tail
  (if a.isCall then [rsp 8 false] ++ core ++ [rsp 8 true, ret] else core ++ [ret], a)

def incTail : List (Item x86_64) :=
  [ins (.inc (.mem (at0 .rax))), ins (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (at0 .rax))))]

/-- The accessor functions: `(name, code, the access emitted in it)`. -/
def functions (cm : CodeModel) (withIe : Bool) : List (String × List (Item x86_64) × Tls.Access) :=
  (accessors cm withIe).flatMap fun (s, sfx, ie) =>
    let (ba, aa) := body cm s ie []
    let (bi, ai) := body cm s ie incTail
    [(s!"{s}{sfx}_addr", ba, aa), (s!"{s}{sfx}_inc", bi, ai)]

/-- The program, and for each accessor function the model of the access emitted in it. -/
def program (cm : CodeModel) (withIe : Bool := true) : Program x86_64 × List (String × TlsModel) :=
  let fs := functions cm withIe
  ({ sections := [⟨.text, fs.flatMap fun (n, b, _) => fn n b⟩, ⟨.tdata, (owns cm).flatMap
        fun (n, _, _, v) => [Item.align 3, Item.label n] ++ (Item.int? 8 v).toList⟩],
     symbols := tlsSymbols cm ++ fs.map (fnSym ·.1) ++ [Tls.tlsGetAddrSymbol] },
   fs.map fun (n, _, a) => (n, a.model))

/-- The local-dynamic fixture for the peephole pass (`gen_ld.s`): under `pic`, the accessors of
the local-dynamic symbols only, each starting with `movq %rbx, %rbx`, outside the TLS sequence,
which the pass deletes (the other programs are refused: `%fs:` absolute operands are allowed,
but the general-dynamic sequence's padding prefixes are opaque bytes). -/
def ldProgram : Program x86_64 × List (String × TlsModel) :=
  let fs := (["lx_own_loc", "lx_own_hid"].flatMap fun s =>
    let (ba, aa) := body .pic s false []
    let (bi, ai) := body .pic s false incTail
    [(s!"{s}_addr", ba, aa), (s!"{s}_inc", bi, ai)]).map fun (n, b, a) => (n, movq .rbx .rbx :: b, a)
  ({ sections := [⟨.text, fs.flatMap fun (n, b, _) => fn n b⟩, ⟨.tdata, (owns .pic).flatMap
        fun (n, _, _, v) => [Item.align 3, Item.label n] ++ (Item.int? 8 v).toList⟩],
     symbols := tlsSymbols .pic ++ fs.map (fnSym ·.1) ++ [Tls.tlsGetAddrSymbol] },
   fs.map fun (n, _, a) => (n, a.model))

/-- An undefined weak thread-local symbol (it may be absent at run time). -/
def weakSym : Symbol := { name := "lx_weak", binding := .weak, type := .tlsObject }

def modelName : TlsModel → String
  | .localExec => "LE" | .initialExec => "IE" | .generalDynamic => "GD" | .localDynamic => "LD"

def cmName : CodeModel → String
  | .nonPic => "nonpic" | .pie => "pie" | .pic => "pic"

def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: tls-gen OUTDIR"; return 2
  IO.FS.createDirAll out
  let mut models := ""
  let mut bad := false
  for cm in [CodeModel.nonPic, .pie, .pic] do
    let (p, ms) := program cm
    let errs := p.check ++ p.checkLink cm (iePic := cm == .pic)
    unless errs.isEmpty do
      IO.eprintln s!"tls-gen ({cmName cm}): {errs.take 5}"
      bad := true
    -- Under `LXA_PEEPHOLE`, through the checked peephole pass.
    ElfOut.writeProgram s!"{out}/gen_{cmName cm}"
      (← peepholeChecked { codeModel := cm, iePic := cm == .pic } p)
    for (f, m) in ms do models := models ++ s!"{cmName cm} {f} {modelName m}\n"
    for ie in [false, true] do
      if let .ok _ := Tls.address cm (tlsSymbols cm ++ [weakSym]) "lx_weak" .rdx ie then
        IO.eprintln s!"tls-gen ({cmName cm}, iePic {ie}): Tls.address accepted the undefined weak lx_weak"
        bad := true
  let (dyn, ms) := program .pic (withIe := false)
  for (f, m) in ms do models := models ++ s!"dyn {f} {modelName m}\n"
  let errs := dyn.check ++ dyn.checkLink .pic
  unless errs.isEmpty do
    IO.eprintln s!"tls-gen (dyn): {errs.take 5}"
    bad := true
  ElfOut.writeProgram s!"{out}/gen_dyn" (← peepholeChecked { codeModel := .pic } dyn)
  -- The local-dynamic fixture: under `LXA_PEEPHOLE`, every self-move must be deleted.
  let (ld, ms) := ldProgram
  for (f, m) in ms do models := models ++ s!"ld {f} {modelName m}\n"
  let errs := ld.check ++ ld.checkLink .pic
  unless errs.isEmpty do
    IO.eprintln s!"tls-gen (ld): {errs.take 5}"
    bad := true
  let ldOut ← peepholeChecked { codeModel := .pic } ld
  if (← peepholeFromEnv).isSome && (ldOut.print.splitOn "movq %rbx, %rbx").length > 1 then
    IO.eprintln "tls-gen (ld): the peephole pass kept a self-move"
    bad := true
  ElfOut.writeProgram s!"{out}/gen_ld" ldOut
  IO.FS.writeFile s!"{out}/models.txt" models
  return if bad then 1 else 0

end TlsGen

def main (args : List String) : IO UInt32 := TlsGen.main args
